"""Generate independent, audited kernel modules from the installed Lean Init."""
import argparse
from collections import Counter, defaultdict
from filecmp import cmp
from graphlib import CycleError, TopologicalSorter
from path_io_test import check_paths
from generated_native import check_runtime_ir, compile_generated, native_entry
import json
import omegamath
from hosted import foundation_files, link_other_roots, make_view
import os
from pathlib import Path
from report import report
import shutil
import subprocess
import tempfile

from check import audit_environment
from strict_lake import MATHLIB_LAKE, isolated_config

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
STRICT_SOURCES = ROOT / "strict/OmegaChecks/InitPort"
DEFAULT_SEED = ROOT / ".lake/build/omega-strict/lib/lean"


def run(*args, **options):
    subprocess.run(args, cwd=ROOT, check=True, **options)


def check_bitvec_literals(environment, type_name):
    output = subprocess.check_output(["lean", HERE / "consumers/BitVecLiterals.lean"], cwd=ROOT, env=environment, text=True)
    if output.splitlines() != [f"7#3 : {type_name} 3", f"0#'⋯ : {type_name} 1"]:
        raise RuntimeError(f"unexpected bitvector literal display: {output}")


def check_array_permutation(environment):
    consumer = HERE / "consumers/ArrayPermutation.lean"
    display = subprocess.check_output(["lean", consumer], cwd=ROOT, env=environment, text=True)
    if display.splitlines() != ["xs ~ ys : Prop", "xs.Perm ys : Prop"]:
        raise RuntimeError(f"unexpected scoped array permutation display: {display}")
    unscoped = """module
prelude
import OmegaInit.Data.Array.Perm
example {α : Type u} (xs : Omega.Array α) : xs ~ xs := Omega.Array.Perm.refl xs
"""
    rejected = subprocess.run(["lean", "--stdin"], cwd=ROOT, env=environment,
                              input=unscoped, text=True, capture_output=True)
    diagnostics = rejected.stdout + rejected.stderr
    if rejected.returncode == 0 or not any(message in diagnostics for message in
                                            ("error: expected token", "error: unexpected token '~'")):
        raise RuntimeError("array permutation notation must require its scope")


def all_modules():
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    lib = Path(prefix) / "lib" / "lean"
    return ["Init", *sorted(".".join(p.relative_to(lib).with_suffix("").parts)
                            for p in (lib / "Init").rglob("*.olean"))]


def snapshot_seed(installed, seed, sources=None, native=None):
    parts = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
    if sources is None:
        modules = [Path("OmegaInit.olean"), *(p.relative_to(installed)
                   for p in (installed / "OmegaInit").rglob("*.olean"))]
    else:
        # Lake keeps artifacts of removed modules in its build directory.
        modules = [Path("OmegaInit.olean"), *(p.relative_to(sources).with_suffix(".olean")
                   for p in (sources / "OmegaInit").rglob("*.lean"))]
    for module in modules:
        if not (installed / module).is_file():
            continue
        copied = []
        for suffix in parts:
            source = (installed / module).with_suffix(suffix)
            if source.is_file():
                dest = (seed / module).with_suffix(suffix)
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, dest)
                copied.append((source, dest))
        if native is None:
            continue
        relative_c = module.with_suffix(".c")
        c = installed.parents[1] / "ir" / relative_c
        if not c.is_file():
            # Detached bundles can borrow the local C only for a byte-identical module.
            c = DEFAULT_SEED.parents[1] / "ir" / relative_c
            if not c.is_file() or len(copied) != len(parts):
                continue
            cached = [(DEFAULT_SEED / dest.relative_to(seed), dest) for _, dest in copied]
            if not all(path.is_file() and cmp(path, dest, shallow=False) for path, dest in cached):
                continue
            copied = cached
        dest = native / relative_c
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(c, dest)
        # The directory may be rebuilt while a module is being collected.
        if not all(cmp(path, snapshot, shallow=False) for path, snapshot in [*copied, (c, dest)]):
            raise ValueError(f"seed changed while collecting {module}")


def cyclic_declarations(path):
    graph = {}
    official_imports = {}
    candidates = defaultdict(set)
    with path.open() as stream:
        for owner, name, dependencies, *original in map(json.loads, stream):
            deps = json.loads(dependencies)
            if not name:
                graph[owner] = set(deps)
                official_imports[owner] = json.loads(original[0])
            else:
                for dep in deps:
                    candidates[owner, dep].add(name)
    list(TopologicalSorter(graph).static_order())
    ancestors = {}
    for owner in TopologicalSorter(official_imports).static_order():
        ancestors[owner] = set(official_imports.get(owner, []))
        for dep in official_imports.get(owner, []):
            ancestors[owner].update(ancestors[dep])

    # A late convenience proof can introduce the reverse of a physical Init
    # dependency. Keep the upstream direction before comparing candidate counts.
    def priority(item):
        (owner, dep), names = item
        return (owner in ancestors[dep], dep not in ancestors[owner], -len(names), owner, dep)

    rejected = {}
    for (owner, dep), names in sorted(candidates.items(), key=priority):
        pending = [dep]
        seen = set()
        while pending and owner not in seen:
            node = pending.pop()
            if node not in seen:
                seen.add(node)
                pending.extend(graph.get(node, set()) - seen)
        if owner in seen:
            rejected.update((n, f"cyclic module dependency from {owner} to {dep}") for n in names)
        else:
            graph[owner].add(dep)
    order = TopologicalSorter({key: sorted(deps) for key, deps in sorted(graph.items())})
    return rejected, list(order.static_order())


def compile_tasks(stage, product, artifact, inventory, raw):
    bridge = stage / "task.c"
    mixed = [stage / "seed", stage / "task-mixed.c"] if (stage / "seed-native/OmegaInit/Core.c").is_file() else []
    run("lake", "env", "lean", "--run", HERE / "TaskNative.lean", artifact, raw, bridge, *mixed)
    if not bridge.exists():
        return
    native = product / "native"
    native.mkdir(exist_ok=True)
    obj = native / "task.o"
    run("leanc", "-DLEAN_EXPORTING", "-I", HERE, "-c", bridge, "-o", obj)
    with inventory.open() as stream:
        installed = {name for mod, name, _, status, _ in map(json.loads, stream)
                     if mod == "Init.Core" and status in {"added", "existing"}}
    required = {"Task.spawn", "Task.map", "Task.bind", "Task.get", "Task.pure",
                "Task.Priority.default", "Task.Priority.max", "Task.Priority.dedicated"}
    if required <= installed:
        consumer = stage / "task-consumer.c"
        run("lean", "-R", STRICT_SOURCES, "-c", consumer, STRICT_SOURCES / "TaskConsumer.lean",
            env={**os.environ, "LEAN_PATH": str(artifact)})
        app = stage / "task-consumer"
        run("leanc", consumer, obj, HERE / "consumers" / "task_consumer.c", "-o", app)
        run(app)


def install_state_runtime(stage, product, artifact, tool, filename):
    bridge = stage / (filename + ".c")
    mixed = []
    seed_owner = {"Reference": "System/ST.c", "StateRef": "Control/StateRef.c",
                  "TaskIO": "System/IO.c", "Promise": "System/Promise.c",
                  "ShareCommon": "ShareCommon.c", "Random": "Data/Random.c"}.get(tool)
    if seed_owner and (stage / "seed-native/OmegaInit" / seed_owner).is_file():
        mixed = [stage / "seed", stage / (filename + "-mixed.c")]
    run("lake", "env", "lean", "--run", HERE / (tool + "Native.lean"), artifact, bridge, *mixed)
    if not bridge.exists():
        return []
    native = product / "native"
    native.mkdir(exist_ok=True)
    objects = []
    if tool == "Promise":
        pinned = stage / "promise-result-d.c"
        run("lean", "-R", HERE, "-c", pinned, HERE / "PromiseResultD.lean")
        pinned_object = native / "promise-result-d.o"
        run("leanc", "-DLEAN_EXPORTING", "-I", stage, "-c", HERE / "promise_result_d.c", "-o", pinned_object)
        objects.append(pinned_object)
    obj = native / (filename + ".o")
    run("leanc", "-DLEAN_EXPORTING", "-I", HERE, "-c", bridge, "-o", obj)
    return [obj, *objects]


def has_interfaces(inventory, required):
    with inventory.open() as stream:
        installed = {(mod, name) for mod, name, _, status, _ in map(json.loads, stream)
                     if status in {"added", "existing"}}
    return all((mod, name) in installed for mod, names in required.items() for name in names)


def check_state_consumer(stage, artifact, tool, filename, objects, *, factory_reader=False):
    consumer = stage / (filename + "-consumer.c")
    run("lean", "-R", STRICT_SOURCES, "-c", consumer, STRICT_SOURCES / (tool + "Consumer.lean"),
        env={**os.environ, "LEAN_PATH": str(artifact)})
    app = stage / (filename + "-consumer")
    flags = []
    if factory_reader:
        reader = stage / "factory-reader.c"
        run("lean", "-R", STRICT_SOURCES, "-c", reader, STRICT_SOURCES / "FactoryReadConsumer.lean",
            env={**os.environ, "LEAN_PATH": str(artifact)})
        flags = ["-DOMEGA_FACTORY_READER", reader]
    if tool == "Promise":
        bridge = (stage / "promise.c").read_text()
        flags = ["-DOMEGA_PROMISE_RESULT=" + native_entry(bridge, "IO_Promise_result_x3f___boxed"),
                 "-DOMEGA_PROMISE_DEFAULT=" + native_entry(bridge, "IO_Promise_resultD___boxed")]
    run("leanc", "-I", HERE, *flags, consumer, *objects, HERE / "consumers" / (filename + "_consumer.c"), "-o", app)
    run(app)


def compile_state_runtime(stage, product, artifact, inventory, tool, filename, required, extra_sources=()):
    objects = install_state_runtime(stage, product, artifact, tool, filename)
    if objects and has_interfaces(inventory, required):
        check_state_consumer(stage, artifact, tool, filename, [*objects, *extra_sources])


def compile_type_name(stage, product, artifact, inventory):
    bridge = stage / "type-name.c"
    mixed = [stage / "seed", stage / "type-name-mixed.c"] if (stage / "seed-native/OmegaInit/Dynamic.c").is_file() else []
    run("lake", "env", "lean", "--run", HERE / "TypeNameNative.lean", artifact, bridge, *mixed)
    if not bridge.exists():
        return
    native = product / "native"
    native.mkdir(exist_ok=True)
    obj = native / "type-name.o"
    run("leanc", "-fPIC", "-c", bridge, "-o", obj)
    with inventory.open() as stream:
        installed = {name for owner, name, _, status, _ in map(json.loads, stream)
                     if owner == "Init.Dynamic" and status in {"added", "existing"}}
    if {"TypeName.mk", "TypeName.typeName"} <= installed:
        consumer = stage / "type-name-consumer.c"
        run("lean", "-R", STRICT_SOURCES, "-c", consumer, STRICT_SOURCES / "TypeNameConsumer.lean",
            env={**os.environ, "LEAN_PATH": str(artifact)})
        app = stage / "type-name-consumer"
        source = bridge.read_text()
        make_name = native_entry(source, "TypeName_mk")
        read_name = native_entry(source, "TypeName_typeNameImpl", prefix="__private_OmegaInit_Dynamic_0__Omega_")
        run("leanc", "-DOMEGA_TYPE_NAME_MK=" + make_name, "-DOMEGA_TYPE_NAME_READ=" + read_name,
            consumer, obj, HERE / "consumers" / "type_name_consumer.c", "-o", app)
        run(app)
        safe_source = (STRICT_SOURCES / "TypeNameConsumer.lean").read_text().replace("public unsafe def", "public def")
        rejected = subprocess.run(["lean", "--stdin"], input=safe_source, text=True, capture_output=True,
                                  env={**os.environ, "LEAN_PATH": str(artifact)})
        if rejected.returncode == 0 or "uses unsafe declaration 'Omega.TypeName.mk'" not in rejected.stdout + rejected.stderr:
            raise ValueError("ordinary code could assign an arbitrary name to a type")



def generate(stage, product, seed, roots, excluded):
    transfer = stage / "transfer"
    artifact = product / "lib"
    inventory = product / "inventory.jsonl"
    omissions = dict.fromkeys(excluded, "explicit exclusion")
    selection = product / "interface-rejections.jsonl"
    run("lake", "build", "omegaAudit", "+OmegaChecks.InitPort.Kernel",
        "+OmegaChecks.InitPort.GeneratedNative", "+OmegaChecks.InitPort.MacroMethodsNative")
    run(*MATHLIB_LAKE, "build", "+OmegaChecks.Interface.Equations",
        "+OmegaChecks.InitPort.Select", "+OmegaChecks.InitPort.DuplicateSites")
    env = audit_environment()
    run("lake", "env", "lean", "--run", HERE / "Kernel.lean", "--prepare-quot", seed)
    order_file = stage / "candidate-order.json"

    def distribute() -> dict[str, list[str]]:
        options = ["--order", order_file] if order_file.exists() else []
        run("lake", "env", "lean", "--run", HERE / "Modules.lean", *options, transfer, seed, artifact, *roots)
        return dict(json.loads((product / "modules.json").read_text()))

    with selection.open("w") as rejected:
        while True:
            exclusions = stage / "exclusions.json"
            exclusions.write_text(json.dumps(sorted(omissions.items())))
            run("lake", "env", "lean", "--run", HERE / "Kernel.lean", seed, transfer, inventory, exclusions,
                *roots, env={**os.environ, "LEAN_ABORT_ON_PANIC": "1"})
            graph = distribute()
            if not order_file.exists():
                try:
                    list(TopologicalSorter(graph).static_order())
                except CycleError:
                    _, order = cyclic_declarations(stage / "candidate-edges.jsonl")
                    order_file.write_text(json.dumps(order))
                    graph = distribute()
            try:
                closure = list(TopologicalSorter(graph).static_order())
            except CycleError:
                new, _ = cyclic_declarations(stage / "candidate-edges.jsonl")
            else:
                results = stage / "selection.jsonl"
                run(env["LEAN"], "--run", HERE / "Select.lean", artifact, seed, transfer, results, *graph, env=env)
                with results.open() as stream:
                    new = dict(map(json.loads, stream))
                if not new:
                    break
            if not new.keys() - omissions.keys():
                raise ValueError(f"no progress resolving {len(new)} rejected declarations")
            for name, why in sorted(new.items()):
                if name not in omissions:
                    print(json.dumps([name, why]), file=rejected)
            omissions.update(new)
            rejected.flush()
    run(env["LEAN"], "--run", HERE / "DuplicateSites.lean", product, env=env)
    graph: dict[str, list[str]] = dict(json.loads((product / "modules.json").read_text()))
    modules = graph.keys()
    closure = list(TopologicalSorter(graph).static_order())
    run("lake", "env", "lean", "--run", HERE / "ExportAxioms.lean", artifact, *graph)
    raw_task = stage / "raw-task.c"
    if "OmegaInit.Core" in modules:
        compile_tasks(stage, product, artifact, inventory, raw_task)
    if "OmegaInit.Dynamic" in modules:
        compile_type_name(stage, product, artifact, inventory)
    if "OmegaInit.System.ST" in modules:
        compile_state_runtime(stage, product, artifact, inventory, "Reference", "reference",
                              {"Init.System.ST": {"ST.Prim.mkRef", "ST.mkRef", "ST.Ref.swap", "ST.Ref.set", "ST.Ref.ptrEq"}})
        if has_interfaces(inventory, {"Init.System.ST": {"ST.Prim.Ref.put", "ST.Ref.put"}}):
            check_state_consumer(stage, artifact, "ReferencePut", "ref_put", [product / "native/reference.o"])
            source = (STRICT_SOURCES / "ReferencePutConsumer.lean").read_text().replace("public unsafe def", "public def")
            safe = subprocess.run(["lean", "--stdin"], input=source, text=True, capture_output=True,
                                  env={**os.environ, "LEAN_PATH": str(artifact)})
            if safe.returncode == 0 or any(f"uses unsafe declaration '{name}'" not in safe.stdout + safe.stderr
                                           for name in ("Omega.ST.Prim.Ref.put", "Omega.ST.Ref.put")):
                raise ValueError("safe client did not reject both unsafe reference writes")
        if has_interfaces(inventory, {"Init.System.ST": {"ST.Prim.Ref.modifyUnsafe"}}):
            check_state_consumer(stage, artifact, "ReferenceModify", "ref_modify", [product / "native/reference.o"])
        pure_state = {"Init.System.ST": {"Void.mk", "ST.pure", "ST.bind", "EST.pure", "EST.bind",
                                         "EST.throw", "EST.tryCatch", "runST", "runEST", "EST.Out.ok.elim",
                                         "EST.Out.error.elim", "instMonadST", "instMonadEST", "instMonadExceptOfEST",
                                         "instMonadAttachST", "instMonadAttachEST", "instInhabitedST", "instInhabitedEST",
                                         "instMonadFinallyST", "instMonadFinallyEST", "instMonadLiftSTEST"}}
        if has_interfaces(inventory, pure_state):
            check_state_consumer(stage, artifact, "PureState", "pure_state", [product / "native" / "reference.o"])
            check_runtime_ir(stage, artifact, "Reference", "PureState")
    if "OmegaInit.Data.Random" in modules:
        install_state_runtime(stage, product, artifact, "Random", "random-state")
    if "OmegaInit.Control.StateRef" in modules:
        compile_state_runtime(stage, product, artifact, inventory, "StateRef", "state_ref", {
            "Init.Control.StateRef": {"StateRefT'.set"},
            "Init.System.ST": {"ST.mkRef", "ST.Ref.set", "ST.Ref.swap"},
        }, [product / "native" / "reference.o"])
    if graph.get("OmegaInit.System.IO") is not None:
        compile_state_runtime(stage, product, artifact, inventory, "TaskIO", "task_io", {
            "Init.System.IO": {"IO.getTaskState", "IO.hasFinished", "IO.wait", "IO.waitAny", "IO.waitAny'", "IO.cancel", "IO.checkCanceled",
                               *(f"{ns}.{name}" for ns in ("BaseIO", "EIO", "IO")
                                 for name in ("asTask", "mapTask", "bindTask", "chainTask", "mapTasks"))},
        })
        paths = install_state_runtime(stage, product, artifact, "PathIO", "path_io")
        path_interfaces = {"Init.System.IO": {"IO.getEnv", "IO.FS.createDir", "IO.FS.removeDir",
                                              "IO.FS.removeFile", "IO.FS.rename", "IO.FS.hardLink", "IO.FS.realPath",
                                              "IO.FS.createTempDir", "IO.appPath", "IO.currentDir", "IO.Process.getCurrentDir",
                                              "IO.Process.setCurrentDir", "System.FilePath.readDir",
                                              *(f"IO.FS.Handle.{op}" for op in ("mk", "lock", "tryLock", "unlock", "isTty",
                                                                                 "flush", "rewind", "truncate", "read",
                                                                                 "write", "getLine", "putStr"))}}
        if paths and has_interfaces(inventory, path_interfaces):
            check_paths(stage, artifact, paths[0], product / "native" / "task_io.o",
                        check_read_into=has_interfaces(inventory, {"Init.System.IO": {"IO.FS.Handle.readBinToEndInto"}}))
    if "OmegaInit.System.Promise" in modules:
        compile_state_runtime(stage, product, artifact, inventory, "Promise", "promise", {
            "Init.System.Promise": {"IO.Promise.new", "IO.Promise.resolve", "IO.Promise.isResolved", "IO.Promise.result?", "IO.Promise.resultD"},
            "Init.Core": {"Task.pure", "Task.get", "Task.map", "Task.bind"},
        }, [raw_task, product / "native/task.o"])
    sharing = []

    def install_sharing():
        sharing.extend(install_state_runtime(stage, product, artifact, "ShareCommon", "share_common"))

    def check_sharing(objects):
        required = {"Init.ShareCommon": {"ShareCommon.StateFactory.mk", "ShareCommon.State.mk",
                                         "ShareCommon.State.shareCommon", "ShareCommonM.run"}}
        if sharing and has_interfaces(inventory, required):
            reader = has_interfaces(inventory, {"Init.ShareCommon": {"ShareCommon.StateFactory.get"}})
            if objects is None:
                check_runtime_ir(stage, artifact, "ShareCommon", "ShareCommon", factory_reader=reader)
            else:
                check_state_consumer(stage, artifact, "ShareCommon", "share_common", objects, factory_reader=reader)
        if sharing and has_interfaces(inventory, {"Init.ShareCommon": {"ShareCommon.Object.eq", "ShareCommon.Object.hash"}}):
            if objects is None:
                check_runtime_ir(stage, artifact, "ShareCommon", "ShareObject")
            else:
                check_state_consumer(stage, artifact, "ShareObject", "share_object", objects)

    string_interfaces = {
        "Init.Data.String.Bootstrap": {"String.push", "String.mk", "String.Internal.length",
                                       "String.Internal.extract", "String.Internal.append"},
        "Init.Data.String.Defs": {"String.append", "String.toUTF8"},
        "Init.Prelude": {"String.ofList", "String.utf8ByteSize", "String.toByteArray", "String.decEq", "String.hash"},
        "Init.Data.String.Basic": {"String.toList", "String.data", "String.decidableLT", "ByteArray.validateUTF8",
                                   *(f"String.Pos.Raw.{n}" for n in ("get", "next", "prev", "atEnd", "isValid"))},
    }
    mixed_interfaces = {"Init.Prelude": {"Lean.Macro.instMonadQuotationMacroM", "Lean.Syntax",
                                          "Lean.Syntax.getNumArgs", "Lean.defaultMaxRecDepth"}}
    compile_generated(stage, product, graph, stage / "seed-native",
                      before_owner={"OmegaInit.ShareCommon": install_sharing},
                      check_sharing=check_sharing,
                      check_bitvec=has_interfaces(inventory, {"Init.Data.BitVec.Basic": {"BitVec.hash", "BitVec.instToString"}}),
                      check_syntax_array=has_interfaces(inventory, {"Init.Prelude": {"Lean.TSyntaxArray.mkImpl", "Lean.TSyntaxArray.rawImpl"}}),
                      check_array_set=has_interfaces(inventory, {"Init.Data.Array.Set": {"Array.set", "Array.setIfInBounds", "Array.set!"}}),
                      check_task_list=has_interfaces(inventory, {"Init.Task": {"Task.mapList"}}),
                      check_pos_raw=has_interfaces(inventory, {"Init.Data.String.PosRaw": {"String.getUTF8Byte",
                        "String.Pos.Raw.offsetBy", "String.Pos.Raw.unoffsetBy", "String.Pos.Raw.byteDistance"},
                        "Init.Data.ByteArray.Basic": {"ByteArray.get"}, "Init.Data.UInt.BasicAux": {"UInt8.toNat"}}),
                      check_char_basic=has_interfaces(inventory, {"Init.Data.Char.Basic": {"Char.ofUInt8", "Char.toUpper"}}),
                      check_vector_ord=has_interfaces(inventory, {"Init.Data.Ord.Vector": {"Vector.compareLex", "Vector.instOrd"}}),
                      check_platform=has_interfaces(inventory, {"Init.System.Platform": {
                          "System.Platform.target", "System.Platform.Internal.getHardwareConcurrency"}}),
                      check_uint_basic=has_interfaces(inventory, {"Init.Data.UInt.BasicAux": {"UInt64.ofNatClamp", "USize.decLe"}}),
                      check_insertion_sort=has_interfaces(inventory, {"Init.Data.Array.InsertionSort": {"Array.insertionSort"}}),
                      check_split_on=has_interfaces(inventory, {"Init.Data.List.SplitOn.Basic": {"List.splitOn", "List.splitOnPTR"}}),
                      check_queue_array=has_interfaces(inventory, {"Init.Data.Queue": {"Std.Queue.toArray"},
                                                                  "Init.Data.Array.Basic": {"Array.swap", "Array.reverse"}}),
                      check_array_basic_aux=has_interfaces(inventory, {"Init.Data.Array.BasicAux": {
                          "Array.mapM'", "Array.mapMonoM", "Array.mapMono"}}),
                      check_array_map=has_interfaces(inventory, {"Init.Data.Array.Basic": {"Array.mapMUnsafe", "Array.mapFinIdxMUnsafe"}}),
                      check_macro_writer=has_interfaces(inventory, {"Init.Prelude": {"Lean.Macro.mkMethodsImp"}}),
                      check_macro_reader=has_interfaces(inventory, {"Init.Prelude": {"Lean.Macro.getMethodsImp"}}),
                      check_list_pointer=has_interfaces(inventory, {"Init.Util": {"ptrEqList"}}),
                      check_pointer_hash=has_interfaces(inventory, {"Init.ShareCommon": {"ShareCommon.Object.ptrHash"}}),
                      check_address_callback=has_interfaces(inventory, {"Init.Util": {"withPtrAddrUnsafe"}}),
                      check_shared_pointer=has_interfaces(inventory, {"Init.ShareCommon": {"ShareCommon.Object.ptrEq"}}),
                      check_pointer_comparison=has_interfaces(inventory, {"Init.Util": {"ptrEq", "withPtrEqUnsafe"}}),
                      check_guarded_pointer=has_interfaces(inventory, {"Init.Util": {"withPtrEq"}}),
                      check_address=has_interfaces(inventory, {"Init.Util": {"ptrAddrUnsafe"}}),
                      check_exclusive=has_interfaces(inventory, {"Init.Util": {"isExclusiveUnsafe"}}),
                      check_borrowed_arrays=has_interfaces(inventory, {
                          "Init.Prelude": {"Array.getInternalBorrowed", "Array.get!InternalBorrowed"},
                          "Init.Data.Array.Basic": {"Array.ugetBorrowed"},
                      }),
                      check_effects=has_interfaces(inventory, {"Init.System.IO": {"unsafeBaseIO", "unsafeEIO", "unsafeIO"}}),
                      check_persistent=has_interfaces(inventory, {"Init.System.IO": {"Runtime.markPersistent"}}),
                      check_mixed=has_interfaces(inventory, mixed_interfaces),
                      check_dynamic=has_interfaces(inventory, {"Init.Dynamic": {
                          "TypeName.mk", "Dynamic.mk", "Dynamic.typeName", "Dynamic.get?"}}),
                      check_thunks=has_interfaces(inventory, {"Init.Core": {
                          "Thunk.mk", "Thunk.pure", "Thunk.get", "Thunk.map", "Thunk.bind",
                          "Thunk.fn", "Thunk.fnImpl", "instInhabitedThunk"}}),
                      check_names=has_interfaces(inventory, {"Init.Prelude": {
                          "Lean.Name.append", "Lean.addMacroScope", "Lean.extractMacroScopes",
                          "Lean.MacroScopesView.review"}}),
                      check_toolchain=has_interfaces(inventory, {"Init.Meta.Defs": {
                          "Lean.getGithash", "Lean.githash", "Lean.version.getSpecialDesc",
                          "Lean.version.specialDesc", "Lean.version.getIsRelease", "Lean.version.isRelease",
                          "Lean.Internal.isStage0", "Lean.Internal.hasLLVMBackend"}}),
                      check_strings=has_interfaces(inventory, string_interfaces),
                      check_string_marks=has_interfaces(inventory, {
                          "Init.Data.String.Defs": {"String.markLinear", "String.propagateMark"},
                          "Init.Data.String.Bootstrap": {"String.push"},
                      }),
                      check_byte_marks=has_interfaces(inventory, {
                          "Init.Data.ByteArray.Basic": {"ByteArray.markLinear", "ByteArray.propagateMark",
                                                        "ByteArray.set!", "ByteArray.copySlice"},
                          "Init.Prelude": {"ByteArray.push", "String.ofByteArray"},
                          "Init.Data.String.Defs": {"String.toUTF8"},
                      }),
                      check_list_search=has_interfaces(inventory, {
                          "Init.Data.List.Control": {"List.anyM", "List.allM"},
                          "Init.Control.Id": {"Id.instMonad"},
                          "Init.Prelude": {"ite"},
                      }),
                      check_decoding=has_interfaces(inventory, {
                          "Init.Data.String.Basic": {"ByteArray.utf8Decode?", "String.Pos.Raw.get?"},
                          "Init.Data.String.Decode": {"ByteArray.utf8DecodeChar?", "String.utf8EncodeCharFast"},
                      }),
                      check_bootstrap=has_interfaces(inventory, {"Init.Data.String.Bootstrap": {
                          "String.Internal.nextWhile", "Substring.Raw.Internal.takeWhile",
                          "String.Internal.foldl", "String.push", "Substring.Raw.Internal.toString",
                          "String.Internal.intercalate"}}),
                      check_rat=has_interfaces(inventory, {
                          "Init.Data.Rat.Basic": {"mkRat", "instReprRat", "instToStringRat"},
                          "Init.Data.String.Defs": {"String.append"},
                          "Init.Data.Nat.Gcd": {"Nat.gcd"},
                      }),
                      check_literals=has_interfaces(inventory, {"Init.Prelude": {"String.ofList", "Char.ofNat"}}))
    with (product / "audit.txt").open("w") as log:
        checked = subprocess.run([ROOT / ".lake/build/bin/omegaAudit", "--exact-roots", artifact, *graph, "--", *closure],
                                 cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT, check=False)
    print((product / "audit.txt").read_text(), end="", flush=True)
    checked.check_returncode()
    with inventory.open() as stream:
        counts = Counter(row[3] for row in map(json.loads, stream))
    print(f"{counts['added']} translated declarations; {counts['existing']} source seed declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for the audited module tree and inventory")
    parser.add_argument("modules", nargs="*", help="official Init roots (default: every installed Init module)")
    parser.add_argument("--seed", type=Path, help="compiled strict OmegaInit seed (default: local strict build)")
    parser.add_argument("--isolated-only", action="store_true",
                        help="publish only the independently replayed library for prelude consumers")
    parser.add_argument("--exclude", action="append", default=[],
                        help="omit a generated candidate; declarations already in the seed cannot be excluded")
    parser.add_argument("--require-complete", action="store_true",
                        help="require checked implementations or unconditional logical boundaries at all official sites")
    parser.add_argument("-j", type=int, default=4, help="parallel jobs for the full OmegaMath consumer build")
    args = parser.parse_args()
    seed = (args.seed or DEFAULT_SEED).resolve()
    target = args.output.resolve()
    if args.j < 1:
        parser.error("the job count must be positive")
    if args.require_complete and args.modules:
        parser.error("--require-complete must scan the entire pinned Init")
    if target.exists():
        parser.error(f"output directory already exists: {target}")
    if any(name != "Init" and not name.startswith("Init.") for name in args.modules):
        parser.error("module roots must belong to Init")
    if args.seed is None:
        run(*MATHLIB_LAKE, "-f", isolated_config(), "build", "OmegaInit")
    if not (seed / "OmegaInit.olean.private").is_file():
        parser.error(f"compiled strict OmegaInit seed missing at {seed}")
    roots = args.modules or all_modules()
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent, prefix=".init-port-") as work:
        stage = Path(work)
        snapshot_seed(seed, stage / "seed", ROOT / "strict" if args.seed is None else None, stage / "seed-native")
        product = stage / "product"
        product.mkdir()
        generate(stage, product, stage / "seed", roots, args.exclude)
        if not args.modules:
            report(product, require_complete=args.require_complete)
            omegamath.build(product, product / "lib", args.j, product / "omegamath-audit.txt")
        library = product / "lib"
        if has_interfaces(product / "inventory.jsonl", {"Init.Core": {"Quotient.mk", "decidable_of_decidable_of_iff"}}):
            run("lean", STRICT_SOURCES / "StrictQuotientFibers.lean", env={**os.environ, "LEAN_PATH": str(library)})
        lex_client = has_interfaces(product / "inventory.jsonl", {"Init.Data.List.Basic": {"List.lex"}}) and (
            library / "OmegaInit/Data/List/Lex.olean").is_file()
        bitwise_client = has_interfaces(product / "inventory.jsonl", {"Init.Data.Nat.Bitwise.Lemmas": {
            "Nat.bitwise_div_two_pow", "Nat.bitwise_mod_two_pow", "Nat.bitwise_mul_two_pow",
            "Nat.shiftLeft_bitwise_distrib", "Nat.shiftRight_bitwise_distrib"}})
        word_rings = has_interfaces(product / "inventory.jsonl", {
            "Init.GrindInstances.Ring.BitVec": {"Lean.Grind.instCommRingBitVec"},
            "Init.GrindInstances.Ring.SInt": {"Lean.Grind.instCommRingISize"},
            "Init.GrindInstances.Ring.UInt": {"Lean.Grind.instCommRingUSize"}})
        ring_client = has_interfaces(product / "inventory.jsonl", {
            "Init.Grind.Ring.Basic": {"Lean.Grind.CommSemiring", "Lean.Grind.Ring"},
            "Init.Data.Nat.Basic": {"Nat.mul_comm", "Nat.mul_add"}})
        int_prod_client = has_interfaces(product / "inventory.jsonl", {"Init.Data.List.Int.Prod": {
            "List.prod_replicate_int", "List.prod_append_int", "List.prod_reverse_int"}})
        array_permutation = has_interfaces(product / "inventory.jsonl", {"Init.Data.Array.Perm": {
            "Array.Perm", "Array.Perm.refl", "Array.Perm.symm", "Array.instTransPerm", "Array.«term_~_»"}})
        if array_permutation:
            check_array_permutation({**os.environ, "LEAN_PATH": str(library)})
        if has_interfaces(product / "inventory.jsonl", {"Init.Meta": {
            "Lean.Parser.Tactic.simpAutoUnfold", "Lean.Parser.Tactic.simpAllAutoUnfold",
            "Lean.Parser.Tactic.dsimpAutoUnfold"}}):
            run("lean", HERE / "consumers/Meta.lean", env={**os.environ, "LEAN_PATH": str(library)})
        extra_tactics = has_interfaces(product / "inventory.jsonl", {"Init.TacticsExtra": {
            "Lean.Parser.Tactic.tacticIterate____", "Lean.Parser.Tactic.tacticRw_mod_cast___"}})
        if extra_tactics:
            run("lean", HERE / "consumers/ExtraTactics.lean", env={**os.environ, "LEAN_PATH": str(library)})
        list_notation = has_interfaces(product / "inventory.jsonl", {
            "Init.Data.List.Notation": {"«term[_]»", "«term%[_|_]»"},
            "Init.NotationExtra": {"tacticFunext___"},
            "Init.Data.List.Basic": {"List.isEmpty"}})
        if list_notation:
            run("lean", HERE / "consumers/ListNotation.lean", env={**os.environ, "LEAN_PATH": str(library)})
        index_control = has_interfaces(product / "inventory.jsonl", {
            "Init.GetElem": {"«term__[_]»", "«term__[_]'_»", "«term__[_]_?»", "«term__[_]_!»"},
            "Init.Control.Basic": {"«term_<&>_»", "«term_<||>_»", "«term_<&&>_»",
                                   "«term_>=>_»", "«term_<=<_»", "«term_=<<_»", "andM", "orM"},
            "Init.Data.Fin.Basic": {"Fin.val_lt_of_le"}})
        if index_control:
            run("lean", HERE / "consumers/IndexAndControl.lean", env={**os.environ, "LEAN_PATH": str(library)})
        polymorphic_ranges = has_interfaces(product / "inventory.jsonl", {
            "Init.Data.Range.Polymorphic.PRange": {"Std.«term*...*»", "Std.«term_...=_»", "Std.«term_<...<_»"}})
        if polymorphic_ranges:
            run("lean", HERE / "consumers/PolymorphicRangeSyntax.lean", env={**os.environ, "LEAN_PATH": str(library)})
        subarray_syntax = has_interfaces(product / "inventory.jsonl", {"Init.Data.Array.Subarray": {
            "Array.toSubarray", "Array.«term__[_:_]»", "Array.«term__[_:]»", "Array.«term__[:_]»"}})
        if subarray_syntax:
            run("lean", HERE / "consumers/SubarraySyntax.lean", env={**os.environ, "LEAN_PATH": str(library)})
        range_syntax = has_interfaces(product / "inventory.jsonl", {"Init.Data.Range.Basic": {
            "Std.Legacy.Range", "Std.Legacy.Range.«term[:_]»", "Std.Legacy.Range.«term[_:_]»",
            "Std.Legacy.Range.«term[:_:_]»", "Std.Legacy.Range.«term[_:_:_]»"}})
        if range_syntax:
            run("lean", HERE / "consumers/LegacyRange.lean", env={**os.environ, "LEAN_PATH": str(library)})
        bitvec_literals = has_interfaces(product / "inventory.jsonl", {"Init.Data.BitVec.Basic": {
            "BitVec.unexpandBitVecOfNat", "BitVec.unexpandBitVecOfNatLt"}})
        if bitvec_literals:
            check_bitvec_literals({**os.environ, "LEAN_PATH": str(library)}, "BitVec")
        if int_prod_client:
            run("lean", HERE / "consumers/ListIntProd.lean", env={**os.environ, "LEAN_PATH": str(library)})
        if word_rings:
            run("lean", HERE / "consumers/WordRings.lean", env={**os.environ, "LEAN_PATH": str(library)})
        if ring_client:
            run("lean", HERE / "consumers/GrindRingDefaults.lean", env={**os.environ, "LEAN_PATH": str(library)})
        if bitwise_client:
            run("lean", HERE / "consumers/NatBitwiseConsumer.lean", env={**os.environ, "LEAN_PATH": str(library)})
        if lex_client:
            run("lean", HERE / "consumers/ListLexConsumer.lean", env={**os.environ, "LEAN_PATH": str(library)})
        string_chars = has_interfaces(product / "inventory.jsonl", {"Init.Data.String.Lemmas.Iterate": {
            "String.Slice.forIn_eq_forIn_chars", "String.forIn_eq_forIn_chars"}})
        if string_chars:
            run("lean", HERE / "consumers/StringCharTraversal.lean", env={**os.environ, "LEAN_PATH": str(library)})
        string_patterns = has_interfaces(product / "inventory.jsonl", {
            "Init.Data.String.Slice": {"String.Slice.Pos.skip?", "String.Slice.Pos.revSkip?"},
            "Init.Data.String.Pattern.Char": {"String.Slice.Pattern.Char.instForwardPatternChar",
                                              "String.Slice.Pattern.Char.instBackwardPatternChar"},
            "Init.Data.String.Pattern.String": {"String.Slice.Pattern.ForwardSliceSearcher.instForwardPattern_1",
                                                "String.Slice.Pattern.BackwardSliceSearcher.instBackwardPattern_1"}})
        if string_patterns:
            run("lean", HERE / "consumers/StringPatternMatchers.lean", env={**os.environ, "LEAN_PATH": str(library)})
        string_search = has_interfaces(product / "inventory.jsonl", {"Init.Data.String.Lemmas.Pattern.Char": {
            "String.Slice.find?_char_eq_find?_beq", "String.Slice.revFind?_char_eq_revFind?_beq"}})
        if string_search:
            run("lean", HERE / "consumers/StringSearchTraversal.lean", env={**os.environ, "LEAN_PATH": str(library)})
        order_factories = has_interfaces(product / "inventory.jsonl", {"Init.Data.Order.Factories": {
            "Std.IsPreorder.of_le", "Std.IsPartialOrder.of_le", "Std.IsLinearPreorder.of_le", "Std.IsLinearOrder.of_le",
            "Std.LawfulOrderMin.of_le_min_iff", "Std.LawfulOrderMin.of_min_le",
            "Std.LawfulOrderMax.of_max_le_iff", "Std.LawfulOrderMax.of_le_max", "LE.ofLT"}})
        if order_factories:
            run("lean", HERE / "consumers/OrderFactoriesConsumer.lean", env={**os.environ, "LEAN_PATH": str(library)})
        if not args.isolated_only:
            hosted = product / "hosted"
            make_view(library, hosted, foundation_files(library))
            link_other_roots(library, hosted)
            consumer = roots[0].replace("Init", "OmegaInit", 1) if args.modules else "OmegaMath"
            probe = f"import {consumer}\n"
            xor_module = "Init.Data.Nat.Bitwise.Basic"
            check_xor = has_interfaces(product / "inventory.jsonl", {xor_module: {"Nat.xor"}})
            if check_xor:
                probe += "import OmegaInit.Data.Nat.Bitwise.Basic\n"
                x = 2**127 + 2**73 + 1
                y = 2**131 + 2**73 + 13
                probe += "example : Omega.Nat.xor 3 5 = 6 := rfl\n"
                probe += f"example : Omega.Nat.xor {x} {y} = {x ^ y} := rfl\n"
            if consumer == "OmegaMath" or consumer == "OmegaInit.Prelude":
                probe += "example {p q : Prop} (h : Omega.And p q) : p := Omega.And.left h\n"
            hosted_env = {**os.environ, "LEAN_PATH": str(hosted)}
            run("lean", "--stdin", text=True, input=probe, env=hosted_env)
            if (hosted / "OmegaInit/Prelude.olean").is_file():
                numerator = 2**137 + 73
                denominator = 2**66 + 3
                division = ("module\npublic import OmegaInit.Prelude\n"
                            "public example : Omega.Nat.div 12 0 = 0 := rfl\n"
                            f"public example : Omega.Nat.div {numerator} {denominator} = {numerator // denominator} := rfl\n")
                run("lean", "--stdin", text=True, input=division, env=hosted_env)
            if bitvec_literals:
                check_bitvec_literals(hosted_env, "Omega.BitVec")
            run("lean", HERE / "consumers/QuotientConsumer.lean", env=hosted_env)
            if extra_tactics:
                run("lean", HERE / "consumers/ExtraTactics.lean", env=hosted_env)
            if list_notation:
                run("lean", HERE / "consumers/ListNotation.lean", env=hosted_env)
            if index_control:
                run("lean", HERE / "consumers/IndexAndControl.lean", env=hosted_env)
            if array_permutation:
                check_array_permutation(hosted_env)
            if polymorphic_ranges:
                run("lean", HERE / "consumers/PolymorphicRangeSyntax.lean", env=hosted_env)
            if subarray_syntax:
                run("lean", HERE / "consumers/SubarraySyntax.lean", env=hosted_env)
            if range_syntax:
                run("lean", HERE / "consumers/LegacyRange.lean", env=hosted_env)
            if int_prod_client:
                run("lean", HERE / "consumers/ListIntProd.lean", env=hosted_env)
            if has_interfaces(product / "inventory.jsonl", {
                    "Init.Data.Iterators.Combinators.Take": {"Std.Iter.take"},
                    "Init.Data.Iterators.Combinators.Monadic.Take": {"Std.Iterators.Types.Take.instIterator"}}):
                run("lean", "-c", stage / "iterator-take-client.c",
                    HERE / "consumers/IteratorTakeConsumer.lean", env=hosted_env)
            if word_rings:
                run("lean", HERE / "consumers/WordRings.lean", env=hosted_env)
            if ring_client:
                run("lean", HERE / "consumers/GrindRingDefaults.lean", env=hosted_env)
            if bitwise_client:
                run("lean", HERE / "consumers/NatBitwiseConsumer.lean", env=hosted_env)
            if lex_client:
                run("lean", HERE / "consumers/ListLexConsumer.lean", env=hosted_env)
            if string_chars:
                run("lean", HERE / "consumers/StringCharTraversal.lean", env=hosted_env)
            if string_patterns:
                run("lean", HERE / "consumers/StringPatternMatchers.lean", env=hosted_env)
            if string_search:
                run("lean", HERE / "consumers/StringSearchTraversal.lean", env=hosted_env)
            if order_factories:
                run("lean", HERE / "consumers/OrderFactoriesConsumer.lean", env=hosted_env)
            if has_interfaces(product / "inventory.jsonl", {
                    "Init.Data.Nat.Lcm": {"Nat.lcm_zero_right", "Nat.gcd_mul_lcm"}}):
                run("lean", HERE / "consumers/NatLcmSimpConsumer.lean", env=hosted_env)
            if has_interfaces(product / "inventory.jsonl", {"Init.Data.Nat.Sqrt.Lemmas": {"Nat.sqrt.eq_1"}}):
                run("lean", HERE / "consumers/NatSqrtDefEqConsumer.lean", env=hosted_env)
            if (hosted / "OmegaInit/Coe.olean").is_file():
                run("lean", HERE / "consumers/CoercionConsumer.lean", env=hosted_env)
            if has_interfaces(product / "inventory.jsonl", {
                    "Init.Data.Fin.Basic": {"Fin.elim0", "Fin.coeToNat", "Fin.instOfNat"}}):
                run("lean", HERE / "consumers/FinBasicConsumer.lean", env=hosted_env)
            if (hosted / "OmegaInit/Core.olean").is_file():
                run("lean", HERE / "consumers/SetoidQuotientConsumer.lean", env=hosted_env)
            if (hosted / "OmegaInit/Ext.olean").is_file():
                run("lean", HERE / "consumers/ThunkExtConsumer.lean", env=hosted_env)
            if args.seed is None and (hosted / "OmegaInit/Grind/Ext.olean").is_file():
                run("lean", HERE / "consumers/GrindExt.lean", env={**hosted_env, "LEAN_ABORT_ON_PANIC": "1"})
            if (hosted / "OmegaInit/Data/Erased.olean").is_file():
                run("lean", HERE / "consumers/ErasedConsumer.lean", env=hosted_env)
            search_modules = ("Data/Array/Lemmas", "Data/List/Monadic", "Data/Vector/Lemmas", "Internal/Order/Lemmas")
            if not args.exclude and all((hosted / "OmegaInit" / (module + ".olean")).is_file() for module in search_modules):
                # Compile the same search laws and observations checked by the stock Lake client
                # against the independently generated public declarations.
                source = (HERE / "consumers/ListSearchConsumer.lean").read_text()
                client = source.replace("import Init.", "import OmegaInit.").replace("_root_.", "Omega.")
                run("lean", "--stdin", text=True, input=client, env=hosted_env)
            if args.seed is None and (hosted / "OmegaInit/Data/List/Nat/Count.olean").is_file():
                run("lean", HERE / "consumers/ListCountTactics.lean",
                    env={**hosted_env, "LEAN_ABORT_ON_PANIC": "1"})
            if has_interfaces(product / "inventory.jsonl", {"Init.Data.List.Basic": {
                    "List.elem", "List.contains", "List.insert"}}):
                run("lean", HERE / "consumers/ListMembership.lean", env=hosted_env)
            if (hosted / "OmegaInit/Data/List/Scan/Basic.olean").is_file():
                run("lean", HERE / "consumers/ListScanConsumer.lean", env=hosted_env)
        product.rename(target)


if __name__ == "__main__":
    main()

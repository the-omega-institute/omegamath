"""Compile downstream mathematical sources against the strict and pinned standard libraries."""
import argparse
from collections import defaultdict
from graphlib import TopologicalSorter
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from strict_lake import COMMON_SRC, MATHLIB, MATHLIB_BUILD, MATHLIB_LAKE, ROOT, host_modules, lake_layout
from hosted import foundation_files, make_view, fingerprint

SRC = ROOT / "src"
AUDIT = MATHLIB_BUILD / "bin/omegaAudit"
BASIS = {"OmegaInit", "OmegaMathlib"}
FOUNDATION_SOURCES = ("src/OmegaInit.lean", "src/OmegaInit/*.lean",
                      "checks/mathlib/src/OmegaMathlib.lean", "checks/mathlib/src/OmegaMathlib/*.lean")
PRODUCT_FOUNDATION_SOURCES = ("src/OmegaMathlib.lean", "src/OmegaMathlib/*.lean")
STRICT_SOURCES = ("strict/OmegaInit.lean", "strict/OmegaInit/*.lean",
                  "strict/OmegaMathlib.lean", "strict/OmegaMathlib/*.lean")
LIBRARY_SOURCES = ("src/OmegaMath.lean", "src/OmegaMath/*.lean", "src/OmegaChecks.lean",
                   "src/OmegaChecks/*.lean", "src/OmegaBuild.lean", "src/OmegaBuild/*.lean")
CERTIFICATE = "OmegaChecks.Interface.Equations"
HOSTED_CERTIFICATE = "OmegaChecks.InitPort.HostedBitwise"


def root(name):
    return name.split(".", 1)[0]


def output(*args, cwd=None, **kwargs):
    return subprocess.check_output(args, cwd=ROOT if cwd is None else cwd, text=True, **kwargs)


def import_graph(lean, pathspecs=None, *, official_basis=False, strict_only=False):
    if pathspecs is None:
        pathspecs = FOUNDATION_SOURCES if official_basis else STRICT_SOURCES
        if not (official_basis or strict_only):
            pathspecs += LIBRARY_SOURCES
    return source_graph(lean, pathspecs)


def source_graph(lean, pathspecs):
    files = output("git", "ls-files", "-co", "--exclude-standard", "-z", "--", *pathspecs).split("\0")
    sources = {}
    for file in files:
        if file and (ROOT / file).is_file():
            path = file.removeprefix("checks/mathlib/").removeprefix("src/").removeprefix("strict/")
            name = path.removesuffix(".lean").replace("/", ".")
            sources[name] = ROOT / file
    return sources, parse_import_graph(lean, sources, cwd=ROOT)


def parse_import_graph(lean, sources, *, cwd):
    """Read Lean imports for a caller-supplied mapping of module names to source files."""
    names = sorted(sources)
    if not names:
        return {}
    result = json.loads(output(lean, "--deps-json", "--stdin", cwd=cwd,
                               input="".join(str(sources[name]) + "\n" for name in names)))
    graph = {}
    for name, row in zip(names, result["imports"], strict=True):
        if row["errors"]:
            raise RuntimeError(f"{name}: {row['errors']}")
        entries = row["result"]["imports"]
        graph[name] = {entry["module"] for entry in entries}
    return graph


def consumers(graph):
    touched = {}
    for name in TopologicalSorter(graph).static_order():
        deps = graph.get(name, ())
        touched[name] = root(name) in {"OmegaInit", "OmegaMathlib", "OmegaMath"} or name == "OmegaBuild.Commands" or any(touched[dep] for dep in deps)
    # Correspondence proofs import both bases deliberately. The Portable modules are clients.
    return sorted(n for n in graph if touched[n] and root(n) not in BASIS | {"OmegaBuild"}
                  and (root(n) != "OmegaChecks" or n.startswith("OmegaChecks.Portable.")))


def closure(graph, roots):
    pending = list(roots)
    seen = set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(dep for dep in graph[name] if dep in graph)
    return list(TopologicalSorter({n: sorted(graph[n] & seen) for n in sorted(seen)}).static_order())


def backend_plan(official_path, names, environment=None, *, prepared=False, lake=None, cwd=None):
    """Read backend restrictions from the exact official artifacts about to be consumed."""
    cwd = Path(cwd).resolve() if cwd is not None else ROOT
    if not names:
        return {"mathlibOnly": {}, "declarations": []}
    if prepared:
        # Run main from the selector module restored with these official artifacts.
        env = {**(os.environ if environment is None else environment), "LEAN_PATH": official_path}
        raw = output("lean", "--stdin", "--run", "OmegaBackendPlan.lean", official_path, *names,
                     input="import OmegaBuild.Plan\n", cwd=cwd, env=env)
    else:
        local = cwd in {ROOT, MATHLIB}
        target = "omegaBackendPlan" if local else "@omegamath/omegaBackendPlan"
        command = (["lake"] if cwd != MATHLIB else MATHLIB_LAKE) if lake is None else lake
        subprocess.run([*command, "build", target], cwd=cwd, env=environment, check=True)
        build = MATHLIB_BUILD if cwd == MATHLIB else ROOT / ".lake/build"
        raw = output(build / "bin/omegaBackendPlan", official_path, *names, cwd=cwd, env=environment)
    plan = json.loads(raw)
    for name, chain in plan["mathlibOnly"].items():
        if name not in names or not chain or chain[0] != name:
            raise RuntimeError(f"invalid backend restriction for {name}: {chain}")
        if root(name) in BASIS:
            raise RuntimeError(f"strict foundation cannot opt out of verification: {name}")
        print(f"Strict build skipped: {' -> '.join(chain)} (compile_only_with_mathlib)", flush=True)
    return plan


def namespace_exports(lean, strict, basis, official_path):
    helper = SRC / "OmegaChecks/Portable/Exports.lean"
    environment = clean_environment()
    subprocess.run([*MATHLIB_LAKE, "build", "+OmegaChecks.Portable.Exports"], cwd=ROOT, env=environment, check=True)
    surface = json.loads(output(*MATHLIB_LAKE, "env", lean, "--run", helper, strict, official_path, *basis, env=environment))
    exports = defaultdict(lambda: defaultdict(list))
    for module, namespace, official, leaf in surface["names"]:
        exports[module][namespace, official].append(leaf)
    seals = defaultdict(list)
    for module, official in surface["seals"]:
        seals[module].append(official)
    return dict(surface["imports"]), exports, seals


def official_module(name):
    if name == "OmegaMathlib":
        # The subset umbrella gathers its admitted ports through the strict import graph.
        return None
    return name.replace("OmegaMathlib", "Mathlib", 1) if root(name) == "OmegaMathlib" else name[5:]


def alias_sections(exports):
    lines = []
    for (namespace, original), leaves in sorted(exports.items()):
        lines.extend([f"namespace {namespace}", f"export {original} ({' '.join(sorted(leaves))})",
                      f"end {namespace}"])
    return lines


def official_basis_source(module, deps, exports, seals):
    upstream = official_module(module)
    imports = {(name, meta) for name, meta in deps}
    finite = {
        "OmegaInit.Data.Slice.Operations": ("OmegaBuild.Finite.Slice", "Omega.Std.Slice",
                                           "_finiteToArray _finiteToList _finiteToListRev"),
        "OmegaInit.Data.String.Iter.Basic": ("OmegaBuild.Finite.String", "Omega.Std.Iter",
                                              "_finiteToStringArray _finiteToStringList"),
        "OmegaInit.Data.String.Iter.Intercalate": ("OmegaBuild.Finite.String", "Omega.Std.Iter",
                                                   "_finiteIntercalateString _finiteJoinString"),
    }.get(module)
    if finite:
        imports.add((finite[0], False))
    if upstream:
        imports.add((upstream, False))
    # These modules declare their word-order instances at private import visibility.
    private_imports = ["import all " + upstream] if module in {
        "OmegaInit.Data.UInt.Package", "OmegaInit.Data.SInt.Package"} else []
    if module == "OmegaInit.Data.Format.Syntax":
        private_imports = ["import OmegaInit.Data.ToString.Name", "import OmegaInit.Data.Format.Instances",
                           "import OmegaInit.Data.Format.Macro"]
    headers = [("public meta import " if meta else "public import ") + name for name, meta in sorted(imports)]
    lines = ["module", *headers, *private_imports, "",
             "/-! Namespace aliases to the pinned public interface. -/", "public section",
             *alias_sections(exports)]
    if module == "OmegaInit.Grind.Interactive":
        lines.insert(lines.index("end Omega.Lean.Parser.Tactic.Grind"),
                     "attribute [scoped grind_parser] _root_.Lean.Parser.Tactic.Grind.withAnnotateState")
    if module in {"OmegaInit.Data.Array.Perm", "OmegaInit.Data.Vector.Perm"}:
        namespace = module.split(".")[-2]
        lines.extend(["", f"namespace Omega.{namespace}",
                      f"attribute [scoped term_parser] _root_.{namespace}.«term_~_»",
                      f"attribute [scoped macro {namespace}.«term_~_»] _root_.{namespace}.«_aux_Init_Data_{namespace}_Perm___macroRules_{namespace}_term_~__1»",
                      f"attribute [scoped app_unexpander _root_.{namespace}.Perm] _root_.{namespace}._aux_Init_Data_{namespace}_Perm___unexpand_{namespace}_Perm_1",
                      f"end Omega.{namespace}"])
    if module == "OmegaInit.Internal.Order.Tactic":
        lines.insert(lines.index("end Omega.Lean.Order"),
                     "attribute [scoped tactic_parser] _root_.Lean.Order.monotonicity")
    if finite:
        source, namespace, names = finite
        lines.extend(["", f"namespace {namespace}", f"export {source} ({names})", f"end {namespace}"])
    if module == "OmegaInit.Data.BitVec.Basic":
        lines.extend(["namespace Omega.BitVec", "attribute [scoped term_parser] _root_.BitVec.«term__#'__»",
                      "end Omega.BitVec"])
    if seals:
        lines.extend(["", "set_option allowUnsafeReducibility true in",
                      "attribute [irreducible] " + " ".join("_root_." + name for name in sorted(seals))])
    return "\n".join(lines) + "\n"


def derived_facades(lean, strict, basis, official_path):
    imports, exports, seals = namespace_exports(lean, str(strict), basis, official_path)
    normal = {name: official_basis_source(name, imports[name], exports[name], []).encode() for name in basis}
    common = {name: official_basis_source(name, imports[name], exports[name], seals[name]).encode() for name in basis}
    return normal, common


def regenerate_facades():
    lean = output("lake", "env", "printenv", "LEAN").strip()
    sources, graph = import_graph(lean, strict_only=True)
    basis = sorted(name for name in graph if root(name) in BASIS)
    if not BASIS.issubset(basis):
        raise RuntimeError("strict foundation roots are missing")
    lake, strict = lake_layout(True)
    subprocess.run([*lake, "build", *("+" + name for name in basis)], cwd=ROOT, check=True)
    generated, _ = derived_facades(lean, strict, basis,
                                   output(*MATHLIB_LAKE, "env", "printenv", "LEAN_PATH").strip())
    changed = []
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temporary:
        for name, content in generated.items():
            relative = sources[name].relative_to(ROOT / "strict")
            target = (SRC if root(name) == "OmegaInit" else MATHLIB / "src") / relative
            if target.resolve() != target:
                raise ValueError(f"refusing to write a facade through a symlink: {target}")
            if target.exists() and target.read_bytes() == content:
                continue
            staged = Path(temporary) / relative
            staged.parent.mkdir(parents=True, exist_ok=True)
            staged.write_bytes(content)
            if target.exists():
                staged.chmod(target.stat().st_mode)
            changed.append((staged, target))
        for staged, target in changed:
            target.parent.mkdir(parents=True, exist_ok=True)
            staged.replace(target)
            print(f"Updated {target.relative_to(ROOT)}")
    print(f"Updated {len(changed)} of {len(basis)} official facade modules")


def backend_artifacts(strict, sources, stage, packages, lean, environment,
                      common_dir=None, *, snapshots=None, hosted=None):
    profile = None
    compiler_inputs = {}
    projection_inputs = {}
    if hosted:
        view, key = hosted
        # Lake's child compiler resolves external modules through the configured library.
        # Keep the verified projection immutable while Lake writes witness artifacts.
        hosted_lib = stage.parent / "hosted-lake"
        if snapshots is not None and view not in snapshots:
            snapshots[view] = artifact_snapshot(view)
        shutil.copytree(view, hosted_lib)
        # Lean resolves a top-level module prefix in the first directory containing it.
        # Stage the checked projection and its consumers in one import directory.
        shutil.copytree(view, stage)
        if snapshots is not None:
            compiler_inputs = artifact_snapshot(hosted_lib)
            expected = {path.relative_to(view): stamp[0] for path, stamp in snapshots[view].items()}
            actual = {path.relative_to(hosted_lib): stamp[0] for path, stamp in compiler_inputs.items()}
            projection_inputs = artifact_snapshot(stage)
            projected = {path.relative_to(stage): stamp[0] for path, stamp in projection_inputs.items()}
            if actual != expected or projected != expected:
                raise RuntimeError(f"Lake's copy differs from the staged hosted projection: {view}")
        profile = (hosted_lib, key)
    lake, library = lake_layout(strict, common_dir, hosted=profile)
    staged = stage_artifacts(lake, {"": library}, sources, stage, packages, lean, environment,
                             cwd=ROOT, snapshots=snapshots)
    if any(not path.is_file() or source_fingerprint(path) != stamp for path, stamp in compiler_inputs.items()):
        raise RuntimeError(f"hosted projection changed during Lake compilation: {hosted_lib}")
    if any(not path.is_file() or source_fingerprint(path) != stamp for path, stamp in projection_inputs.items()):
        raise RuntimeError(f"staged consumers replaced a projected artifact: {stage}")
    return staged


def stage_artifacts(lake, libraries, sources, stage, packages, lean, environment, *, cwd, snapshots=None):
    """Stage the exact Lean import artifacts selected by the caller's Lake workspace."""
    cwd = Path(cwd).resolve()
    stage_path = cwd / stage
    libraries = {name: (cwd / path).resolve() for name, path in libraries.items()}
    packages = {(cwd / path).resolve() for path in packages}
    library_paths = set(libraries.values())
    paths = [(cwd / path).resolve() for path in
             output(*lake, "env", "printenv", "LEAN_PATH", cwd=cwd, env=environment).strip().split(os.pathsep)]
    syslib = (cwd / output(lean, "--print-libdir", cwd=cwd, env=environment).strip()).resolve()
    if len(set(paths)) != len(paths) or set(paths) != {*packages, *library_paths, syslib}:
        raise RuntimeError(f"unexpected Lake import path: {paths}")

    # Querying the facets builds the selected modules through the normal Lake graph.
    # Lake supplies both the actual source owner and the resulting olean in request order.
    targets = [f"+{name}:{facet}" for name in sources for facet in ("lean", "olean")]
    queried = output(*lake, "query", *targets, cwd=cwd, env=environment).splitlines() if targets else []
    resolved = [(cwd / path).resolve() for path in queried]
    expected_paths = []
    hashes = {}
    for name, source in sources.items():
        base = Path(*name.split("."))
        lib = libraries.get(root(name), libraries[""])
        source = cwd / source
        artifact = lib / base.with_suffix(".olean")
        if snapshots is not None and (source.resolve() != source or artifact.resolve() != artifact):
            raise RuntimeError(f"unexpected linked source or artifact for {name}")
        expected_paths.extend([source.resolve(), artifact.resolve()])
        if any((directory / base.with_suffix(".olean")).exists() for directory in paths if directory != lib):
            raise RuntimeError(f"dependency shadows project module {name}")
        trace = json.loads((lib / base.with_suffix(".trace")).read_text())["outputs"]
        parts = [*trace["o"], *(trace[key] for key in ("rs", "r") if key in trace)]
        for part in parts:
            digest, suffix = part.split(".", 1)
            if suffix not in {"olean", "olean.server", "olean.private", "ir", "ir.sig"}:
                raise ValueError(f"unexpected import artifact {part} for {name}")
            relative = base.with_suffix("." + suffix)
            staged = stage_path / relative
            staged.parent.mkdir(parents=True, exist_ok=True)
            compiled_part = lib / relative
            if snapshots is not None and compiled_part.resolve() != compiled_part:
                raise RuntimeError(f"unexpected linked compiler artifact: {compiled_part}")
            shutil.copyfile(compiled_part, staged)
            hashes[staged] = digest
        if stage_path / base.with_suffix(".olean") not in hashes:
            raise RuntimeError(f"no olean in Lake output trace for {name}")
    if resolved != expected_paths:
        raise RuntimeError("Lake selected an unexpected source file or artifact for the requested modules")
    # Audit and publish these exact immutable bytes, even if another Lake build follows.
    if snapshots is not None:
        snapshots[stage] = artifact_snapshot(stage_path)
    actual = output(lean, "--run", SRC / "OmegaChecks/Portable/ArtifactHashes.lean",
                    input="\n".join(map(str, hashes)), cwd=cwd, env=environment).splitlines()
    for (file, expected), observed in zip(hashes.items(), actual, strict=True):
        if expected != observed:
            raise RuntimeError(f"artifact differs from its Lake trace: {file}")
    if snapshots is not None and artifact_snapshot(stage_path) != snapshots[stage]:
        raise RuntimeError(f"staged compiler artifacts changed during trace verification: {stage}")
    return os.pathsep.join(map(str, [stage_path, *(path for path in paths if path not in library_paths)]))


def publish(tree, destination):
    # Switch complete artifact sets atomically. Existing Lean processes may retain
    # their resolved generation. Identical builds reuse the same generation.
    destination = destination.absolute()
    store = destination.with_name(f".{destination.name}.generations")
    store.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256()
    for file in sorted(tree.rglob("*")):
        if not file.is_file():
            continue
        if file.suffix == ".lean":
            file.unlink()
            continue
        digest.update(str(file.relative_to(tree)).encode() + b"\0")
        with file.open("rb") as artifact:
            digest.update(hashlib.file_digest(artifact, "sha256").digest())
    generation = store / digest.hexdigest()
    with (store / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if destination.is_symlink():
            if destination.readlink().parent != Path(store.name):
                raise ValueError(f"output belongs to another build: {destination}")
        elif destination.exists():
            destination.rmdir()  # Only a new, empty, or previously managed output is safe.
        if not generation.exists():
            tree.rename(generation)
        with tempfile.TemporaryDirectory(dir=store) as temp:
            link = Path(temp) / "current"
            link.symlink_to(generation.relative_to(destination.parent), target_is_directory=True)
            link.replace(destination)
    print(f"Lean artifacts: {destination}", flush=True)


def source_fingerprint(path):
    with path.open("rb") as file:
        digest = hashlib.file_digest(file, "sha256").digest()
        stat = os.fstat(file.fileno())
    return digest, stat.st_ino, stat.st_ctime_ns


def artifact_snapshot(directory):
    return {path: source_fingerprint(path) for path in directory.rglob("*") if path.is_file()}


def verify_artifact_snapshots(snapshots):
    for tree, expected in snapshots.items():
        if artifact_snapshot(tree) != expected:
            raise RuntimeError(f"staged artifacts changed during the backend check: {tree}")


def atomic_json(path, value):
    with tempfile.TemporaryDirectory(dir=path.parent) as temp:
        file = Path(temp) / path.name
        file.write_text(json.dumps(value, separators=(",", ":")) + "\n")
        file.replace(path)


def clean_environment():
    excluded = {"LEAN_PATH", "LEAN_SRC_PATH", "OMEGA_OFFICIAL_AXIOM_REPORT", "OMEGA_CACHE_CONSUMER_MODE"}
    return {key: value for key, value in os.environ.items()
            if key not in excluded and not key.startswith("OMEGA_FROZEN_")}


def compare_consumers(strict_path, official_path, modules, basis, environment, *, report=None):
    """Compare prepared artifact paths with the upstream audit executable."""
    env = {**environment, "OMEGA_CACHE_CONSUMER_MODE": "common-interface"}
    if report is not None:
        env.update(OMEGA_CACHE_CONSUMER_MODE="official-interface", OMEGA_OFFICIAL_AXIOM_REPORT=str(report))
    subprocess.run([AUDIT, "--consumer", strict_path, official_path, *modules, "--basis", *basis],
                   cwd=ROOT, env=env, check=True)
    if report is not None and not report.is_file():
        raise RuntimeError(f"consumer audit did not produce its official axiom report: {report}")


def reference_packages():
    manifest = json.loads((MATHLIB / "lake-manifest.json").read_text())
    return {(MATHLIB / manifest["packagesDir"] / package["name"] / ".lake/build/lib/lean").resolve()
            for package in manifest["packages"]}


def check(only, backend="mathlib", destination=None, *, basis_roots=None, common_roots=()):
    lean = output("lake", "env", "printenv", "LEAN").strip()
    scoped = basis_roots is not None
    sources, graph = import_graph(lean)
    selected = consumers(graph)
    portable_clients = [name for name in selected if name.startswith("OmegaChecks.Portable.")]
    if only or scoped:
        if set(only) - set(selected):
            raise ValueError(f"outside the strict downstream closure: {sorted(set(only) - set(selected))}")
        selected = sorted(set(only))
    if not selected and not basis_roots:
        raise RuntimeError("no downstream consumers selected")
    print(f"Portable consumer targets ({len(selected)}): {' '.join(selected)}", flush=True)
    all_basis = {name for name in graph if root(name) in BASIS}
    facades, facade_graph = import_graph(lean, official_basis=True)
    if all_basis != set(facades):
        raise RuntimeError(f"standard and strict module trees differ: {sorted(all_basis ^ set(facades))}")
    roots = [*selected, *basis_roots] if scoped else selected if only else [*selected, *all_basis]
    modules = closure(graph, roots)
    basis = [n for n in modules if root(n) in BASIS]
    downstream = [n for n in modules if root(n) not in BASIS | {"OmegaBuild"}]
    # The admission-only profile covers the designated portable clients and the entire basis.
    if not scoped and backend == "both":
        common_roots = [*all_basis, *portable_clients]
    common_modules = closure(graph, common_roots)
    compiled = dict.fromkeys([*modules, *common_modules])
    strict_sources = {name: sources[name] for name in compiled}
    official_graph = {**graph, **facade_graph}
    official_sources = {name: facades[name] if root(name) in BASIS else sources[name]
                        for name in closure(official_graph, compiled)}
    if backend == "both":
        certificate_roots = [CERTIFICATE]
        if host_modules(graph, compiled):
            certificate_roots.append(HOSTED_CERTIFICATE)
        certificates = closure(graph, certificate_roots)
        for name in certificates:
            official_sources[name] = sources[name]

    tracked = set()
    if backend != "mathlib":
        tracked.update(strict_sources.values())
        tracked.update(sources[name] for name in closure(graph, ["OmegaChecks.InitCompiler"]))
    tracked.update(official_sources.values())
    tracked.update(ROOT / file for file in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"))
    tracked.update(MATHLIB / file for file in ("lakefile.toml", "lake-manifest.json"))
    tracked.update([Path(__file__), SRC / "OmegaChecks/strict_lake.py", SRC / "OmegaChecks/Portable/ArtifactHashes.lean"])
    if backend != "mathlib":
        tracked.update((SRC / "OmegaBuild/Commands.lean", SRC / "OmegaBuild/Plan.lean", SRC / "OmegaChecks/hosted.py"))
        tracked.update(sources[n] for n in closure(graph, ["OmegaChecks.InitPort.Hosted"]))
    if backend == "both":
        tracked.update(sources[name] for name in closure(graph, ["OmegaChecks.Portable.Exports"]))
    source_hashes = {path: source_fingerprint(path) for path in tracked}
    packages = reference_packages()
    environment = clean_environment()
    if destination:
        destination = Path(destination).absolute()
        destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="omega-portable-", dir=destination.parent if destination else None) as temp:
        temp = Path(temp).resolve()
        strict, official = (temp / x for x in ("strict", "standard"))
        snapshots = {}
        official_path = backend_artifacts(False, official_sources, official, packages,
                                          lean, environment, snapshots=snapshots)
        skipped = {}
        mixed = set()
        if backend != "mathlib":
            plan = backend_plan(official_path, list(compiled), environment, cwd=MATHLIB)
            skipped = plan["mathlibOnly"]
            strict_sources = {n: path for n, path in strict_sources.items() if n not in skipped}
            downstream = [n for n in downstream if n not in skipped]
            common_modules = closure(graph, [n for n in common_roots if n not in skipped])
            strict.mkdir()
            if strict_sources:
                if backend == "both":
                    # Host-only predecessors also import Init. They share the hosted
                    # comparison with any Omega clients that depend on them.
                    mixed = host_modules(graph, strict_sources) & strict_sources.keys()
                isolated_sources = {n: p for n, p in strict_sources.items() if n not in mixed}
                strict_path = backend_artifacts(True, isolated_sources, strict, packages, lean,
                                                environment, snapshots=snapshots)
                if mixed:
                    projection = Path(temp) / "projection"
                    files = foundation_files(strict)
                    key = fingerprint(strict, files)
                    make_view(strict, projection, files, snapshot=True)
                    snapshots[projection] = artifact_snapshot(projection)
                    required = set(closure(graph, mixed))
                    witnesses = {n: p for n, p in strict_sources.items()
                                 if n in required and root(n) not in BASIS | {"OmegaMath"}}
                    hosted_stage = Path(temp) / "witnesses"
                    hosted_path = backend_artifacts(True, witnesses, hosted_stage, packages, lean,
                                                   environment, snapshots=snapshots, hosted=(projection, key))

        def compare_command(names):
            if not mixed.isdisjoint(names):
                return [AUDIT, "--hosted-consumer", strict, hosted_stage, hosted_path]
            return [AUDIT, "--consumer", strict_path]
        def comparison_groups(names, ports):
            pure = [n for n in names if n not in mixed]
            if pure or ports:
                yield pure, [AUDIT, "--consumer", strict_path]
            hosted_names = set(names) & mixed
            if hosted_names:
                prerequisites = set(closure(graph, hosted_names))
                yield [n for n in names if n in prerequisites], compare_command(hosted_names)

        if common_modules:
            common_basis = [name for name in common_modules if root(name) in BASIS]
            normal, common = derived_facades(lean, strict, common_basis, official_path)
            common_downstream = [name for name in common_modules if root(name) not in BASIS | {"OmegaBuild"}]
            common_sources = {name: official_sources[name] for name in [*common_modules, *certificates]}
            for name, expected in normal.items():
                if facades[name].read_bytes() != expected:
                    raise RuntimeError(f"{facades[name]} does not re-export the compiled strict interface")
                path = COMMON_SRC.joinpath(*name.split(".")).with_suffix(".lean")
                path.parent.mkdir(parents=True, exist_ok=True)
                if not path.exists() or path.read_bytes() != common[name]:
                    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
                        f.write(common[name])
                    os.replace(f.name, path)
                source_hashes[path] = source_fingerprint(path)
                if source_hashes[path][0] != hashlib.sha256(common[name]).digest():
                    raise RuntimeError(f"generated interface changed before compilation: {path}")
                common_sources[name] = path
            common_path = backend_artifacts(False, common_sources, Path(temp) / "common", packages,
                                            lean, environment, COMMON_SRC, snapshots=snapshots)
        if backend == "both":
            subprocess.run([*MATHLIB_LAKE, "build", "omegaAudit"], cwd=ROOT, env=environment, check=True)
        verify_artifact_snapshots(snapshots)
        if common_modules:
            for clients, command in comparison_groups(common_downstream, common_basis):
                subprocess.run([*command, common_path, *clients, "--basis", *common_basis], cwd=ROOT,
                               env={**environment, "OMEGA_CACHE_CONSUMER_MODE": "common-interface"}, check=True)
            print(f"Common computational interface checked: {len(common_basis)} basis modules, "
                  f"{len(common_downstream)} downstream modules", flush=True)
        if backend == "both":
            staged_report = Path(temp) / "official-axioms.json"
            report_data = {"backend": "mathlib", "consumerModules": [], "declarations": []}
            declaration_rows = {}
            for clients, command in comparison_groups(downstream, basis):
                subprocess.run([*command, official_path, *clients, "--basis", *basis],
                               cwd=ROOT, env={**environment, "OMEGA_CACHE_CONSUMER_MODE": "official-interface",
                                              "OMEGA_OFFICIAL_AXIOM_REPORT": str(staged_report)},
                               check=True)
                for row in json.loads(staged_report.read_text())["declarations"]:
                    name = row["name"]
                    if declaration_rows.setdefault(name, row) != row:
                        raise RuntimeError(f"inconsistent official axiom measurement for {name}")
            report_data["consumerModules"] = downstream[:]
            report_data["declarations"] = [declaration_rows[n] for n in sorted(declaration_rows)]
            # Supplemental common-interface checks may cover unrelated consumers.
            reported = {name: skipped[name] for name in modules if name in skipped}
            report_data["mathlibOnly"] = reported
            report_data["declarations"].extend(row for row in plan["declarations"] if row["module"] in reported)
            report_data["consumerModules"].extend(reported)
            atomic_json(staged_report, report_data)
        verify_artifact_snapshots(snapshots)
        for path, original in source_hashes.items():
            if source_fingerprint(path) != original:
                raise RuntimeError(f"source changed during the backend check: {path}")
        if destination:
            keep = set(official_sources)
            if only and backend == "both":
                keep = set(closure(official_graph, [*modules, *certificates]))
            for name in official_sources.keys() - keep:
                base = official.joinpath(*name.split("."))
                for artifact in base.parent.glob(base.name + ".*"):
                    if artifact.is_file():
                        artifact.unlink()
            publish(strict if backend == "strict" else official, destination)
        if backend == "both":
            report_name = "selected-official-axioms.json" if only or scoped else "official-axioms.json"
            report = ROOT / ".lake/build/omega-checks" / report_name
            report.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=report.parent) as report_dir:
                local_report = Path(report_dir) / report.name
                shutil.copyfile(staged_report, local_report)
                local_report.replace(report)
            print(f"Official declaration axiom dependencies: {report}", flush=True)
            print(f"Dual compilation and exported declarations checked: {len(downstream)} modules")
        else:
            print(f"{backend} backend compiled {len(downstream)} downstream modules (single backend)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="restrict the local check to these consumers")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--regenerate-facades", action="store_true", help="write official aliases from the strict ports")
    modes.add_argument("--backend", choices=("both", "strict", "mathlib"), default="mathlib",
                        help="compile one backend locally or verify both (the admission check)")
    parser.add_argument("--output", type=Path, help="publish importable Lean artifacts into this directory")
    args = parser.parse_args()
    if args.regenerate_facades:
        if args.modules or args.output:
            parser.error("--regenerate-facades takes no module selection or artifact output")
        regenerate_facades()
    else:
        check(args.modules, args.backend, args.output)

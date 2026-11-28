"""Run from anywhere in this checkout. --incremental temporarily edits two clean sources."""
import argparse
import csv
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import portable
import scope as affected_scope
from portable import BASIS, closure, root
from strict_lake import BUILD, COMMON_SRC, MATHLIB, MATHLIB_BUILD, MATHLIB_LAKE, lake_layout

ROOT = Path(__file__).resolve().parents[2]
LIB = ROOT / BUILD / "lib/lean"
SRC = ROOT / "src"


STRICT = BASIS | {"OmegaMath"}
TOPIC = "OmegaMath.Projective"
AUDIT = portable.AUDIT
# Resolved once: each `lake env` call re-reads the workspace configuration.
ENV = {}
FIB_ITERATOR = """Omega.Nat.rec (motive := fun _ => Omega.Bool → Omega.Nat)
    (Omega.Bool.rec Omega.Nat.zero Omega.Nat.zero.succ)
    (fun _ pair => Omega.Bool.rec (pair .true) ((pair .true).add (pair .false))) n .false"""


def run(*args):
    return subprocess.run(args, cwd=ROOT, text=True, check=True)


def build(targets):
    lake, _ = lake_layout(True)
    run(*lake, "build", *("+" + target for target in targets))


@cache
def library_graph():
    return portable.import_graph(ENV["LEAN"])[1]


def terminal_modules(graph, names):
    imported = {dep for name in names for dep in graph[name]}
    return sorted(set(names) - imported)


def library_backend_candidates(graph, names):
    # Mixed witnesses can use the concrete strict implementation. Only resolve
    # their official artifacts if the command is reachable.
    reachable = {"OmegaBuild.Commands"}
    for name in names:
        if graph[name] & reachable:
            reachable.add(name)
    return [name for name in names if name in reachable and root(name) != "OmegaBuild"]


def library_mathlib_only(graph, targets):
    candidates = library_backend_candidates(graph, closure(graph, targets))
    if not candidates:
        return {}
    run(*MATHLIB_LAKE, "build", *("+" + name for name in terminal_modules(graph, candidates)))
    return portable.backend_plan(audit_environment()["LEAN_PATH"], candidates, cwd=MATHLIB)["mathlibOnly"]


def check_library(selected=()):
    graph = library_graph()
    for name in selected:
        if name not in graph or root(name) not in STRICT | {"OmegaChecks", "OmegaBuild"}:
            raise ValueError(f"unknown Omega module {name}")
    # The backend command frontend and planner run in the official environment.
    support = {name for name in selected if root(name) == "OmegaBuild"}
    if support:
        run("lake", "build", *("+" + name for name in terminal_modules(graph, support)))
        selected = [name for name in selected if name not in support]
        if not selected:
            return
    # Imported-only modules and new modules outside an umbrella are both in scope.
    if not selected or "OmegaChecks.Audit" in selected:
        modules = sorted(name for name in graph if root(name) in STRICT)
    else:
        modules = [name for name in closure(graph, selected) if root(name) in STRICT]
    targets = set(modules) | set(selected)
    if not selected:
        # Build every external witness against the actual strict implementation.
        targets.update(name for name in graph if root(name) == "OmegaChecks")
    dependencies = closure(graph, targets)
    skipped = library_mathlib_only(graph, targets)
    if skipped:
        modules = [name for name in modules if name not in skipped]
        targets.update(name for name in dependencies if root(name) != "OmegaBuild")
        targets.difference_update(skipped)
    if targets:
        build(terminal_modules(graph, targets))
    roots = terminal_modules(graph, modules)
    if roots:
        run(*MATHLIB_LAKE, "build", "omegaAudit")
        subprocess.run([AUDIT, "--exact-roots", LIB, *roots, "--", *modules],
                       cwd=ROOT, env=audit_environment(), check=True)


def lake_environment(lake=None):
    if lake is None:
        lake, _ = lake_layout(True)
    script = "import json, os; print(json.dumps(dict(os.environ)))"
    output = portable.output(*lake, "env", sys.executable, "-c", script, env=portable.clean_environment())
    return json.loads(output)


def lean(*args, **options):
    return subprocess.run([ENV["LEAN"], *map(str, args)], cwd=ROOT, env=ENV, text=True, check=True, **options)


@cache
def audit_environment():
    return lake_environment(MATHLIB_LAKE)


def audit(name, modules, paths, error=None):
    args = [AUDIT, "--exact", name, os.pathsep.join(map(str, paths)), *modules]
    result = subprocess.run(args, cwd=ROOT, env=audit_environment(), capture_output=True, text=True)
    output = result.stdout + result.stderr
    if error is None:
        if result.returncode:
            raise RuntimeError(output)
        print(output.strip(), flush=True)
    elif not result.returncode or error not in output:
        raise RuntimeError(f"Expected audit failure containing {error!r}: {output}")
    else:
        print(f"{name}: rejected ({error})", flush=True)


def check_audits():
    check_library()
    run(*MATHLIB_LAKE, "build", "+OmegaChecks.Portable.Common")
    check_representation()
    build(["OmegaChecks.ModuleSurface"])
    with tempfile.TemporaryDirectory(prefix="omega-olean-") as tmp:
        tmp = Path(tmp)
        for name, source, reason in [
            ("UnusedAxiom", "module\nprelude\nimport OmegaInit.Prelude\npublic axiom hiddenAssumption : Prop\n",
             "hiddenAssumption"),
            ("ImplicitInit", "module\nimport OmegaInit.Prelude\n", "unknown module prefix 'Init'"),
        ]:
            source_file = tmp / f"{name}.lean"
            source_file.write_text(source)
            lean("-R", tmp, "-o", tmp / f"{name}.olean", source_file)
            audit(name, ["OmegaInit.Prelude", name], [tmp, LIB], reason)
    check_standard_admission()
    check_module_surface()
    check_consumer_exports()


def check_consumer_exports():
    name = "ConsumerExportProbe"
    local = ("public def A.item : Prop := ∀ p : Prop, p → p\n"
             "public def B.item : Prop := ∀ p q : Prop, p → q → p\n")
    alias = "namespace Visible\nexport A (item)\nend Visible\n"
    generated = "public inductive Choice where | first | second\n"
    size_of = ("public import Init\npublic import OmegaInit.Prelude\n"
               "public structure Wrapper where value : Omega.Nat\n"
               "public noncomputable def derivedSize : Nat := sizeOf (Wrapper.mk Omega.Nat.zero.succ)\n")
    field = ("public import OmegaInit.Prelude\npublic section\n"
             "abbrev FieldReceiver := Omega.Nat\n"
             "def Omega.Nat.projectField (value : FieldReceiver) := value\n")
    field_alias = "namespace Nat\nexport _root_.Omega.Nat (projectField)\nend Nat\n"
    alias_method = (field.replace("def Omega.Nat.", "def Example.")
                    + "namespace Omega.Nat\nexport _root_.Example (projectField)\nend Omega.Nat\n")
    official = audit_environment()
    with tempfile.TemporaryDirectory(prefix="omega-exports-") as directory:
        tmp = Path(directory)
        for strict_code, official_code, error, marker in [
            (field + field_alias, field + field_alias, False, "Compared"),
            (field, field, True, "field resolution mismatch for Omega.Nat.projectField"),
            (alias_method, alias_method, True, "field resolution mismatch for Omega.Nat.projectField"),
            ((field + field_alias).replace("projectField", "gcd"),
             (field + field_alias).replace("projectField", "gcd"), True,
             "field resolution mismatch for Omega.Nat.gcd"),
            (local + alias, local + alias, False, "Compared"),
            (local + alias, local, True, "missing consumer alias Visible.item for A.item"),
            (local, local + alias, True, "additional official-side consumer alias Visible.item for A.item"),
            (local + alias, local + alias.replace("export A", "export B"), True,
             "missing consumer alias Visible.item for A.item"),
            ("public import OmegaInit.Prelude\nnamespace Public\nexport Omega.And (left)\nend Public",
             "public import OmegaInit.Prelude\nnamespace Public\nexport Omega.And (left)\nend Public",
             False, "1 roots"),
            (generated, generated, False, "Choice.casesOn"),
            (size_of + "example : derivedSize = 1 := rfl\n",
             size_of + "example : derivedSize = 2 := rfl\n", True, "Wrapper"),
            (local, "public import Lean\n" + local + "public section\nrun_meta do\n"
             "  discard <| Lean.Meta.getEqnsFor? `Nat.mul\n"
             "  discard <| Lean.Meta.getUnfoldEqnFor? `Nat.mul", False, "Nat.mul.eq_1"),
            (local, "public import Lean\n" + local + "public section\nopen Lean in\nrun_cmd Elab.Command.liftCoreM do\n"
             "  addDecl (.thmDecl {name := `Nat.mul.eq_1, levelParams := [], "
             "type := mkConst `True, value := mkConst `True.intro})", True,
             "additional official-side consumer export Nat.mul.eq_1"),
            (local, local + "public def proof_manual := A.item\n", True,
             "additional official-side consumer export proof_manual"),
            (local, local + "private def proof_internal := A.item\n", False, "Compared"),
            (generated, "set_option genCtorIdx false in\n" + generated +
             "public def Choice.ctorIdx (_ : Choice) : Nat := 0\n", True,
             "additional official-side consumer export Choice.ctorIdx"),
        ]:
            paths = []
            for side, header, body, env in [("strict", "module\nprelude\n", strict_code, ENV),
                                            ("official", "module\n", official_code, official)]:
                base = tmp / side
                base.mkdir(exist_ok=True)
                path = base / (name + ".lean")
                path.write_text(header + body + "\n")
                subprocess.run([env["LEAN"], "-R", base, "-o", path.with_suffix(".olean"), path],
                               cwd=ROOT, env=env, check=True)
                paths.append(os.pathsep.join([str(base), env["LEAN_PATH"]]))
            result = subprocess.run([AUDIT, "--consumer", *paths, name], cwd=ROOT, env=official,
                                    text=True, capture_output=True)
            if (result.returncode != 0) != error or marker not in result.stdout + result.stderr:
                raise RuntimeError(f"Expected {marker!r}: {result.stdout}{result.stderr}")

        # Exercise the frozen host protocol using the same compiled local declarations.
        certificate = tmp / "certificate.json"
        inventory = tmp / "inventory.json"
        environment = {**official, "OMEGA_FROZEN_INVENTORY": str(inventory),
                       "OMEGA_FROZEN_CERTIFICATE": str(certificate)}
        for side, env in [("strict", ENV), ("official", official)]:
            base = tmp / side
            source = base / (name + ".lean")
            header = "module\nprelude\n" if side == "strict" else "module\n"
            source.write_text(header + local)
            subprocess.run([env["LEAN"], "-R", base, "-o", source.with_suffix(".olean"), source],
                           cwd=ROOT, env=env, check=True)
        for key, error in [("ns(ns(n0,1:A),4:item)", None),
                           ("ns(ns(n0,1:A),7:missing)", "frozen declaration missing from compiled comparison")]:
            inventory.write_text(json.dumps([{"moduleName": name, "paired": [key],
                                              "officialOnly": [], "strictOnly": []}]))
            result = subprocess.run([AUDIT, "--consumer", *paths, name], cwd=ROOT, env=environment,
                                    text=True, capture_output=True)
            if error is None:
                if result.returncode or json.loads(certificate.read_bytes()) != []:
                    raise RuntimeError(f"Expected a frozen comparison certificate: {result.stdout}{result.stderr}")
                certificate.unlink()
            elif not result.returncode or error not in result.stderr or certificate.exists():
                raise RuntimeError(f"Expected {error!r}: {result.stdout}{result.stderr}")


def check_representation():
    # Legacy importers load private .olean data. Cover ordinary elaboration in both file formats.
    examples = [
        ("p", "Omega.And.left h", None),
        ("p", "h p (fun hp _ => hp)", "Function expected"),
        ("∀ r : Prop, (p → q → r) → r", "h", "Type mismatch"),
        ("p", "by\n  change ∀ r : Prop, (p → q → r) → r at h\n  exact h p (fun hp _ => hp)",
         "'change' tactic failed"),
    ]
    consumers = [
        ("import OmegaInit.Prelude\n" + f"example {{p q : Prop}} (h : Omega.And p q) : {goal} := {term}\n", error)
        for goal, term, error in examples
    ]
    consumers.append(("import OmegaMathlib.Data.Nat.Fib.Basic\n"
                      f"example (n : Omega.Nat) : Omega.Eq (Omega.Nat.fib n) ({FIB_ITERATOR}) := Omega.rfl\n",
                      "Type mismatch"))
    consumers.append(("import OmegaInit.Prelude\n"
                      "example (a : Omega.Nat) : Omega.Eq a.pred "
                      "(Omega.Nat.rec Omega.Nat.zero (fun n _ => n) a) := Omega.rfl\n", "Type mismatch"))
    for lake in [["lake"], list(MATHLIB_LAKE), lake_layout(True)[0]]:
        env = lake_environment(lake)
        for header in ["", "module\n"]:
            for consumer, error in consumers:
                source = header + consumer
                result = subprocess.run([env["LEAN"], "--stdin"], cwd=ROOT, env=env,
                                        input=source, capture_output=True, text=True)
                output = result.stdout + result.stderr
                if error is None and result.returncode or error is not None and (
                    result.returncode == 0 or error.lower() not in output.lower()
                ):
                    raise RuntimeError(f"Unexpected consumer result for {lake}:\n{source}\n{output}")


def check_fibonacci_reduction():
    profiles = {"publication": ["lake"], "official": list(MATHLIB_LAKE),
                "common": lake_layout(False, COMMON_SRC)[0], "strict": lake_layout(True)[0]}
    module = "OmegaMathlib.Data.Nat.Fib.Basic"
    for mode, lake in profiles.items():
        env = lake_environment(lake)
        for header in ("", "module\n"):
            prefix = header + f"import {module}\n"
            named = "example : Omega.Eq (Omega.Nat.fib Omega.Nat.zero) Omega.Nat.zero := Omega.Nat.fib_zero\n"
            # Check the endpoints and an input whose evaluation uses several additions.
            closed = [f"example : Omega.Eq (Omega.Nat.fib Omega.Nat.zero{'.succ' * n}) "
                      f"Omega.Nat.zero{'.succ' * value} := Omega.rfl\n" for n, value in [(0, 0), (5, 5)]]
            boolean = f"example (n : Omega.Nat) : Omega.Eq (Omega.Nat.fib n) ({FIB_ITERATOR}) := Omega.rfl\n"
            for body, accepts in [(named, True), (boolean, False), *((s, mode in {"publication", "official"}) for s in closed)]:
                proc = subprocess.run([ENV["LEAN"], "--stdin"], input=prefix + body, cwd=ROOT, text=True,
                                      env=env, capture_output=True)
                if accepts != (proc.returncode == 0) or (not accepts and "type mismatch" not in proc.stdout.lower()):
                    raise RuntimeError(f"Unexpected Fibonacci reduction in {mode}:\n{prefix}{body}{proc.stdout}{proc.stderr}")


def check_module_surface():
    port = "OmegaMathlib.Logic.Function.Defs"
    prelude = "OmegaInit.Prelude"
    core = "OmegaInit.Core"
    for lake in [["lake"], list(MATHLIB_LAKE), lake_layout(True)[0]]:
        env = lake_environment(lake)
        header = "module\nprelude\nimport OmegaInit.Data.Nat.Basic\nopen Omega.Nat\n"
        for expression, visible in [("Omega.Nat.add_comm", True), ("add_comm", False)]:
            result = subprocess.run([env["LEAN"], "--stdin"], cwd=ROOT, env=env,
                                    input=header + f"#check {expression}\n", capture_output=True, text=True)
            if (result.returncode == 0) != visible or (not visible and "unknownIdentifier" not in result.stdout):
                raise RuntimeError(f"Unexpected visibility of {expression}: {result.stdout}{result.stderr}")
    with tempfile.TemporaryDirectory(prefix="omega-module-") as directory:
        tmp = Path(directory)
        # Lean resolves a module prefix in the first matching directory on the search path.
        (tmp / "OmegaInit").mkdir()
        for artifact in (LIB / "OmegaInit").glob("Prelude.*"):
            (tmp / "OmegaInit" / artifact.name).symlink_to(artifact)
        for name, imports, body, reason in [
            ("OmegaMathlib.EmptyModuleProbe", [], "", "no official module Mathlib.EmptyModuleProbe"),
            ("OmegaInit.EmptyModuleProbe", [], "", "no official module Init.EmptyModuleProbe"),
            (port, [prelude], "namespace And\nexport Omega.And (left)\nend And", None),
            (core, [prelude], "namespace And\nexport Omega.And (left)\nend And", None),
            (core, [prelude], "import all OmegaInit.Prelude\nattribute [local semireducible] Omega.Nat.add", None),
            (port, [prelude], "attribute [class] Omega.True", "public class registration mismatch for Omega.True"),
            (core, [prelude], "attribute [class] Omega.True", "public class registration mismatch for Omega.True"),
            ("OmegaInit", [prelude], "attribute [class] Omega.True", "unmatched class registration"),
            (core, [prelude], "import all OmegaInit.Prelude\nset_option allowUnsafeReducibility true in\n"
             "attribute [semireducible] Omega.Nat.add",
             "unverified public reducibility override for Omega.Nat.add"),
            ("OmegaInit.Data.Nat.Basic", [prelude],
             "import all OmegaInit.Prelude\nattribute [local semireducible] Omega.Nat.mul\n"
             "public theorem Omega.Nat.mul_zero (n : Omega.Nat) : "
             "Omega.Eq (n.mul Omega.Nat.zero) Omega.Nat.zero := Omega.rfl",
             "protected modifier mismatch for Omega.Nat.mul_zero"),
            (core, [prelude], "@[expose, match_pattern] public def Omega.Iff (a b : Prop) := "
             "Omega.And (a → b) (b → a)", "unmatched match_pattern attribute for Omega.Iff"),
            (core, [], "noncomputable section\n@[simp] public abbrev Omega.inline {α : Sort u} (a : α) := a", None),
            (core, [prelude], "@[simp] public abbrev Omega.Iff (a b : Prop) := Omega.And (a → b) (b → a)",
             "unmatched public simp unfolding for Omega.Iff"),
            (core, [prelude], "namespace Omega.OnlyHere\nexport Omega.And (left)\nend Omega.OnlyHere",
             "unmatched public alias Omega.OnlyHere.left"),
            ("OmegaInit", [prelude], "namespace Omega.OnlyHere\nexport Omega.And (left)\nend Omega.OnlyHere",
             "unmatched export alias in the OmegaInit umbrella"),
            (port, [prelude], "namespace Omega.PublicProjection\nexport Omega.And (left)\nend Omega.PublicProjection",
             "unmatched public alias Omega.PublicProjection.left"),
            (port, [prelude], "namespace Nat\nexport Omega.Bool (rec)\nend Nat", "unmatched public alias Nat.rec"),
        ]:
            source = tmp.joinpath(*name.split(".")).with_suffix(".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            header = ["module", "prelude", *("public import " + dep for dep in imports)]
            source.write_text("\n".join([*header, body, ""]))
            lean("-R", tmp, "-o", source.with_suffix(".olean"), source)
            audit(name, [*imports, name], [tmp, LIB], reason)

        # Supply the class-registering artifact to a fresh client and use the same expression
        # with the standard facade. The two actual elaboration results motivate the rejection.
        fixture = tmp / "ClassRegistration.lean"
        fixture.write_text("module\nprelude\npublic import OmegaInit.Prelude\nattribute [class] Omega.True\n")
        lean("-R", tmp, "-o", fixture.with_suffix(".olean"), fixture)
        for env, module, accepted in [(ENV, "ClassRegistration", True),
                                      (audit_environment(), prelude, False)]:
            source = f"module\nprelude\nimport {module}\nexample [h : Omega.True] : Omega.True := h\n"
            env = {**env, "LEAN_PATH": os.pathsep.join([str(tmp), env["LEAN_PATH"]])} if accepted else env
            result = subprocess.run([env["LEAN"], "--stdin"], env=env, cwd=ROOT,
                                    input=source, text=True, capture_output=True)
            if (result.returncode == 0) != accepted or (not accepted and "invalid binder annotation" not in result.stdout):
                raise RuntimeError(f"Unexpected class-binder result for {module}: {result.stdout}{result.stderr}")

        for name in [core, "OmegaInit"]:
            source = tmp.joinpath(*name.split(".")).with_suffix(".lean")
            source.write_text(f"module\nprelude\npublic import all {prelude}\n")
            result = subprocess.run([ENV["LEAN"], "-R", tmp, source], cwd=ROOT, env=ENV,
                                    capture_output=True, text=True)
            if result.returncode == 0 or "cannot use `all` with `public import`" not in result.stdout:
                raise RuntimeError(f"Expected Lean to reject public import all: {result.stdout}{result.stderr}")

        # Import the syntax infrastructure to produce a real public parser entry.
        # The layer audit independently rejects that import in a strict library.
        probe = tmp / "SyntaxProbe.lean"
        probe.write_text("""import OmegaChecks.ModuleSurface
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  searchPathRef.modify (System.FilePath.mk args.head! :: ·)
  let env ← importModules #[{module := args[1]!.toName}] {} (level := .exported)
  discard <| OmegaChecks.ModuleSurface.check env
""")
        with tempfile.TemporaryDirectory(prefix="omega-class-") as directory:
            classes = Path(directory)
            definition = classes / "OmegaInit/Prelude.lean"
            definition.parent.mkdir()
            # Exercise just the elaborator metadata, including both output-position arrays.
            nonempty = "public axiom Omega.Nonempty (α : Sort u) : Prop"
            registered = nonempty + "\nattribute [class] Omega.Nonempty"
            for body, accepted in [
                (registered, True),
                (nonempty, False),
                (registered + "\nattribute [univ_out_params u] Omega.Nonempty", False),
                ("public axiom Omega.HAdd (α : Type u) (β : Type v) (γ : Type w) : Type\n"
                 "attribute [class] Omega.HAdd\nattribute [univ_out_params w] Omega.HAdd", False),
            ]:
                definition.write_text("module\nprelude\n" + body + "\n")
                lean("-R", classes, "-o", definition.with_suffix(".olean"), definition)
                result = subprocess.run([ENV["LEAN"], "--run", probe, classes, prelude], cwd=ROOT, env=ENV,
                                        capture_output=True, text=True)
                if ((result.returncode == 0) != accepted or
                        (not accepted and "public class registration mismatch" not in result.stderr)):
                    raise RuntimeError(f"Unexpected class metadata for {body}: {result.stdout}{result.stderr}")
        for name, body, kind in [
            (port, 'notation "$$$" => Omega.True', "parser"),
            (core, 'notation "$$$" => Omega.True', "parser"),
            (core, 'public instance : Inhabited Omega.Nat := ⟨Omega.Nat.zero⟩', "instance"),
            (core, '@[deprecated "use Omega.True.intro" (since := "1")] public theorem '
             'Omega.oldIntro : Omega.True := Omega.True.intro', "environment extension"),
        ]:
            source = tmp.joinpath(*name.split(".")).with_suffix(".lean")
            source.write_text(f"module\nprelude\npublic import Lean\npublic import {prelude}\n{body}\n")
            lean("-R", tmp, "-o", source.with_suffix(".olean"), source)
            result = subprocess.run([ENV["LEAN"], "--run", probe, tmp, name], cwd=ROOT, env=ENV,
                                    capture_output=True, text=True)
            if result.returncode == 0 or f"no elaboration correspondence for public {kind}" not in result.stderr:
                raise RuntimeError(f"Expected {kind} rejection in {name}: {result.stdout}{result.stderr}")


def check_standard_admission():
    # Compile the negative fixtures against the same upstream artifacts as the admitted library.
    init = "OmegaInit.Data.Nat.Basic"
    prime = "OmegaMathlib.Data.Nat.Prime.Defs"
    original = "OmegaMath.Projective.Local"
    with tempfile.TemporaryDirectory(prefix="omega-pred-") as directory:
        tmp = Path(directory)
        prelude = "OmegaInit.Prelude"
        source = tmp / "OmegaInit/Prelude.lean"
        source.parent.mkdir()
        source.write_text("module\nprelude\n@[expose] public section\nnamespace Omega\n"
                          "inductive Nat where\n  | zero\n  | succ (n : Nat)\n"
                          "@[no_expose] noncomputable def Nat.pred : Nat → Nat := Nat.rec Nat.zero (fun n _ => n)\n"
                          "end Omega\n")
        lean("-R", tmp, "-o", source.with_suffix(".olean"), source)
        audit(prelude, [prelude], [tmp], "legacy importer can unfold the hidden implementation of Omega.Nat.pred")
    with tempfile.TemporaryDirectory(prefix="omega-name-") as tmp:
        tmp = Path(tmp)
        for name, declaration, error in [
            (init, "def Omega.Nat.add", "official owner of Nat.add is Init.Prelude"),
            (init, "def OutsideOmega", "public name outside Omega"),
            (init, "def Omega.Nat.unknownOfficialName", "missing official declaration Nat.unknownOfficialName"),
            (prime, "def Omega.Nat.Prime", "public binder mismatch for Omega.Nat.Prime"),
            (prime, "def Omega.Nat.unknownMathlibName", "missing official declaration Nat.unknownMathlibName"),
            (prime, "def Omega.Nat.add", "official owner of Nat.add is Init.Prelude"),
            (original, "def Omega.Projective.localValue", None),
            (original, "axiom Omega.Projective.unused", "inadmissible declaration Omega.Projective.unused"),
        ]:
            source = tmp / (name.replace(".", "/") + ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            marker = "/-! Omega original. -/\n" if name == original else ""
            body = "" if declaration.startswith("axiom ") else " := ∀ p : Prop, p → p"
            source.write_text(f"module\nprelude\n{marker}public {declaration} : Prop{body}\n")
            lean("-R", tmp, "-o", source.with_suffix(".olean"), source)
            audit(name, [name], [tmp], error)
    with tempfile.TemporaryDirectory(prefix="omega-interface-") as directory:
        tmp = Path(directory)
        always_prime = tmp / "OmegaMathlib/Data/Nat/Prime/Defs.lean"
        always_prime.parent.mkdir(parents=True)
        always_prime.write_text("module\nprelude\npublic import OmegaInit.Prelude\n"
                                "/-! Omega original. -/\n"
                                "public def Omega.Nat.Prime (_ : Omega.Nat) : Prop := Omega.True\n")
        lean("-R", tmp, "-o", always_prime.with_suffix(".olean"), always_prime)
        audit(prime, ["OmegaInit.Prelude", prime], [tmp, LIB], "certificate statement mismatch for Omega.Nat.Prime")
        fib = "OmegaMathlib.Data.Nat.Fib.Basic"
        altered = tmp / "OmegaMathlib/Data/Nat/Fib/Basic.lean"
        altered.parent.mkdir(parents=True)
        altered.write_text("module\nprelude\npublic import OmegaInit.Prelude\n"
                           "public def Omega.Nat.fib (n : Omega.Nat) : Omega.Nat := n\n")
        lean("-R", tmp, "-o", altered.with_suffix(".olean"), altered)
        audit(fib, ["OmegaInit.Prelude", fib], [tmp, LIB], "certificate statement mismatch for Omega.Nat.fib")
        altered.write_text("module\nprelude\npublic import OmegaInit.Prelude\n"
                           f"public noncomputable def Omega.Nat.fib (n : Omega.Nat) : Omega.Nat := {FIB_ITERATOR}\n")
        lean("-R", tmp, "-o", altered.with_suffix(".olean"), altered)
        audit(fib, ["OmegaInit.Prelude", fib], [tmp, LIB],
              "legacy importer can unfold the hidden implementation of Omega.Nat.fib")
        # A transitive dependency on project-specific mathematics invalidates a standard port.
        reverse = tmp / "OmegaMathlib/Reverse.lean"
        reverse.write_text("module\nprelude\nimport OmegaMath.Data.Nat\n")
        lean("-R", tmp, "-o", reverse.with_suffix(".olean"), reverse)
        audit("OmegaMathlib.Reverse", [*closure(library_graph(), ["OmegaMath.Data.Nat"]), "OmegaMathlib.Reverse"],
              [tmp, LIB], "forbidden strict import")


def versions(artifacts):
    return {name: path.stat().st_mtime_ns for name, path in artifacts.items()}


def check_incremental():
    graph = library_graph()
    # Track the strict libraries and every mathematical check importing them.
    imports = {name: set(closure(graph, [name])) for name in graph if root(name) in STRICT | {"OmegaChecks"}}
    modules = sorted(name for name, deps in imports.items() if any(root(dep) in STRICT for dep in deps))
    skipped = library_mathlib_only(graph, modules)
    modules = [name for name in modules if name not in skipped]
    targets = terminal_modules(graph, modules)
    build(targets)
    artifacts = {name: LIB / (name.replace(".", "/") + ".olean") for name in modules}
    manifest = json.loads((MATHLIB / "lake-manifest.json").read_text())
    mathlib = MATHLIB / manifest["packagesDir"] / "mathlib/.lake/build/lib/lean"
    for name in modules:
        for dep in graph[name]:
            if root(dep) == "Mathlib":
                artifacts[dep] = mathlib / (dep.replace(".", "/") + ".olean")

    def dependents(module):
        return {name for name in modules if module in imports[name]}

    probes = [
        ("src/OmegaMath/SeparateTopicProbe.lean", None,
         "module\nprelude\npublic import OmegaInit\n", set()),
        ("src/OmegaMath/Projective.lean", "he.symm\n", "he.symm.symm.symm\n", {TOPIC}),
        ("src/OmegaMath/Projective.lean", None,
         "\npublic theorem Omega.Projective.probe (p : Omega.Nat) : Omega.Eq p p := Omega.rfl\n",
         dependents(TOPIC)),
        ("strict/OmegaInit/Prelude.lean", None,
         "\npublic theorem Omega.congrFun' {α β : Sort u} {f g : α → β} (h : Omega.Eq f g) (a : α) : Omega.Eq (f a) (g a) := Omega.congrArg (fun k : α → β => k a) h\n",
         dependents("OmegaInit.Prelude")),
    ]
    for filename, replace, text, expected in probes:
        path = ROOT / filename
        run("git", "diff", "--quiet", "HEAD", "--", filename)
        before = versions(artifacts)
        new_file = not expected
        original = b"" if new_file else path.read_bytes()
        if replace is None:
            modified = original + text.encode()
        else:
            if original.count(replace.encode()) != 1:
                raise RuntimeError(f"Expected one proof fragment in {filename}")
            modified = original.replace(replace.encode(), text.encode())
        with path.open("xb" if new_file else "wb") as out:
            out.write(modified)
        try:
            build(targets)
            after = versions(artifacts)
            changed = {m for m in after if before[m] != after[m]}
            print(f"{filename}: rebuilt {sorted(changed)}", flush=True)
            if changed != expected:
                raise RuntimeError(f"Expected {sorted(expected)}")
        finally:
            if path.read_bytes() != modified:
                raise RuntimeError(f"{filename} changed during the probe; leaving it intact")
            if new_file:
                path.unlink()
            else:
                path.write_bytes(original)
            build(targets)


def check_ordinary_importer():
    # A fresh product importer applies the project's declarations to Lean Init types.
    subprocess.run(["lake", "build", *("+" + name for name in sorted(affected_scope.IMPORTER_INPUTS))],
                   cwd=ROOT, env=portable.clean_environment(), check=True)
    env = lake_environment(["lake"])
    subprocess.run([env["LEAN"], "--stdin"], cwd=ROOT, env=env, check=True, text=True, input="""
import OmegaMath
import OmegaChecks.Portable.Common
example : Omega.Nat.fib 0 = 0 := rfl
example : Omega.Nat.fib 5 = 5 := rfl
example (n : Nat) : Omega.Nat.fib (n + 2) = Omega.Nat.fib n + Omega.Nat.fib (n + 1) :=
  OmegaChecks.Portable.Common.fibonacciRecurrence n
example {p q : Prop} (h : p ∧ q) : p := OmegaChecks.Portable.Common.projectLeft h
""")


def check_product_correspondence():
    witness = ROOT / affected_scope.PRODUCT_WITNESS
    environment = lake_environment(["lake"])
    lean = environment["LEAN"]
    imports = portable.parse_import_graph(lean, {"ProductCorrespondence": witness},
                                          cwd=ROOT)["ProductCorrespondence"]
    product = sorted(name for name in imports if root(name) in STRICT)
    reference = sorted(name for name in imports if root(name) == "Mathlib")
    unknown = imports - set(product) - set(reference) - {"Init", "Lean"}
    if unknown or not product or not reference:
        raise RuntimeError(f"unexpected product correspondence imports: {sorted(imports)}")
    clean = portable.clean_environment()
    subprocess.run(["lake", "build", *("+" + name for name in product)], cwd=ROOT, env=clean, check=True)
    subprocess.run([*MATHLIB_LAKE, "build", *(f"@mathlib/+{name}:olean" for name in reference)],
                   cwd=ROOT, env=clean, check=True)
    runtime = Path(portable.output(lean, "--print-libdir", env=clean).strip()).resolve()
    product_lib = (ROOT / ".lake/build/lib/lean").resolve()
    product_path = [Path(path).resolve() for path in environment["LEAN_PATH"].split(os.pathsep)]
    reference_path = [Path(path).resolve() for path in audit_environment()["LEAN_PATH"].split(os.pathsep)]
    packages = portable.reference_packages()
    if set(product_path) != {product_lib, runtime} or set(reference_path) != {
            (MATHLIB_BUILD / "lib/lean").resolve(), runtime, *packages}:
        raise RuntimeError(f"unexpected product or reference Lean paths: {product_path}, {reference_path}")
    search_path = [product_lib, *(path for path in reference_path if path in packages), runtime]
    subprocess.run([lean, "-j1", witness], cwd=ROOT, check=True,
                   env={**clean, "LEAN_PATH": os.pathsep.join(map(str, search_path))})
    print(f"Product mathematical correspondence verified: {witness.relative_to(ROOT)}", flush=True)


def check_generated_init():
    with tempfile.TemporaryDirectory(prefix="omega-generated-init-") as directory:
        product = Path(directory) / "port"
        run(sys.executable, "-B", SRC / "OmegaChecks/InitPort/build.py", product,
            "Init.Prelude", "Init.Data.List.Impl", "Init.Data.List.TakeDrop", "Init.Data.Nat.Coprime")
        environment = {**ENV, "LEAN_PATH": str(product / "lib")}
        # The upstream addition helper must preserve the strict seed's definitional reduction.
        source = ("module\nprelude\nimport all OmegaInit.Prelude\n"
                  "attribute [local semireducible] Omega.Nat.add\n"
                  "example (x : Omega.Nat) : Omega.Eq (x.add .zero) x := Omega.rfl\n")
        subprocess.run([ENV["LEAN"], "--stdin"], cwd=ROOT, text=True, input=source, check=True,
                       env=environment)
        subprocess.run([ENV["LEAN"], "--stdin"], cwd=ROOT, env=environment, text=True, check=True,
                       input="""module
prelude
import OmegaInit.Data.List.Basic
example {α : Type} (a : α) :
    Omega.Eq (Omega.List.reverse (Omega.List.cons a .nil)) (Omega.List.cons a .nil) := Omega.rfl
""")
        # These two official modules prove the same public equations with different private helpers.
        names = ("Omega.List.take.eq_def", "Omega.List.takeWhile.eq_def")
        for module in ("OmegaInit.Data.List.Impl", "OmegaInit.Data.List.TakeDrop"):
            probe = f"module\nprelude\nimport {module}\n" + "".join(f"#print axioms {n}\n" for n in names)
            result = subprocess.run([ENV["LEAN"], "--stdin"], cwd=ROOT, env=environment,
                                    text=True, input=probe, stdout=subprocess.PIPE, check=True)
            for name in names:
                if f"'{name}' does not depend on any axioms" not in result.stdout:
                    raise RuntimeError(f"{module}: {result.stdout}")
        # GCD has a builtin reduction even though its public official body is sealed.
        coprime = "example : Nat.Coprime (.succ (.succ .zero)) (.succ (.succ (.succ .zero))) := rfl\n"
        official_import = "module\nprelude\nimport Init.Data.Nat.Coprime\n"
        subprocess.run([ENV["LEAN"], "--stdin"], cwd=ROOT, text=True, check=True,
                       input=official_import + coprime, env={**ENV, "LEAN_PATH": ""})
        strict_import = "module\nprelude\nimport OmegaInit.Data.Nat.Coprime\nopen Omega\n"
        strict = subprocess.run([ENV["LEAN"], "--stdin"], cwd=ROOT, text=True, capture_output=True,
                                input=strict_import + coprime, env=environment)
        if strict.returncode:
            if "Nat.gcd" not in strict.stdout or "not exposed" not in strict.stdout:
                raise RuntimeError(strict.stdout + strict.stderr)
            run(sys.executable, "-B", SRC / "OmegaChecks/InitPort/report.py", product)
            with (product / "init-public-reductions.tsv").open() as stream:
                boundaries = {row["declaration"]: row for row in csv.DictReader(stream, delimiter="\t")}
            row = boundaries["Nat.Coprime"]
            if (row["strictDependencyPath"] != "Omega.Nat.Coprime -> Omega.Nat.gcd" or
                    row["officialReductionMechanism"] != "builtin natural-number reduction"):
                raise RuntimeError(f"Unreported public reduction difference: {row}")


def full_check(incremental=False):
    manifests = {directory / "lake-manifest.json" for directory in (ROOT, MATHLIB)}
    initial = {path: path.read_bytes() for path in manifests}
    check_ordinary_importer()
    check_product_correspondence()
    check_audits()
    check_generated_init()
    run(sys.executable, "-B", SRC / "OmegaChecks/portable.py", "--backend", "both")
    check_fibonacci_reduction()
    if incremental:
        check_incremental()
    for path, contents in sorted(initial.items()):
        if path.read_bytes() != contents:
            raise RuntimeError(f"Lake manifest changed: {path}")
        print(f"{path.relative_to(ROOT)} SHA-256: {hashlib.sha256(contents).hexdigest()}")


def scoped_check(scope):
    if scope["shared"]:
        print(f"Shared Omega inputs changed: {' '.join(scope['shared'])}", flush=True)
        ENV.update(lake_environment())
        full_check()
        return
    if not affected_scope.cache_targets(scope):
        print("No affected Omega modules", flush=True)
        return
    print(f"Affected Omega library and witness targets: {' '.join(scope['library'])}", flush=True)
    if scope["library"]:
        ENV.update(lake_environment())
        check_library(scope["library"])
    if affected_scope.importer_affected(scope):
        check_ordinary_importer()
    if scope["basis"] or scope.get("product"):
        check_product_correspondence()
    if affected_scope.report_file(scope):
        portable.check(scope["consumers"], "both", basis_roots=scope["basis"], common_roots=scope["common"])
    if affected_scope.FIBONACCI in scope["basis"]:
        check_fibonacci_reduction()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--incremental", action="store_true")
    modes.add_argument("--library", nargs="*", metavar="MODULE",
                       help="build selected Omega modules and audit their strict import closure")
    modes.add_argument("--full", action="store_true", help="run the complete audit and regression probes")
    modes.add_argument("--write-scope", type=Path, help="plan from the CI changed-path manifest")
    parser.add_argument("--changed", type=Path, default=os.environ.get("CI_CHANGED_PATHS_FILE"))
    parser.add_argument("--scope", type=Path, default=os.environ.get("OMEGA_SCOPE_FILE"))
    parser.add_argument("--cache-targets", type=Path, help="write the cache restore roots during planning")
    args = parser.parse_args()
    if args.write_scope:
        if not args.changed or not args.cache_targets or args.scope:
            parser.error("--write-scope requires --changed and --cache-targets")
        scope = affected_scope.discover(args.changed)
        args.write_scope.write_text(json.dumps(scope) + "\n")
        targets = affected_scope.cache_targets(scope)
        args.cache_targets.write_text("".join(name + "\n" for name in targets))
        report = affected_scope.report_file(scope)
        if output := os.environ.get("GITHUB_OUTPUT"):
            with open(output, "a") as stream:
                if targets:
                    print(f"targets-file={args.cache_targets}", file=stream)
                if report:
                    print(f"report-file={report}", file=stream)
        print(f"Omega scope: {len(targets)} cache roots, {len(scope['consumers'])} consumer targets, "
              f"{len(scope['common'])} common targets", flush=True)
    elif args.library is not None:
        ENV.update(lake_environment())
        check_library(args.library)
    elif args.full or args.incremental or not (args.scope or args.changed):
        ENV.update(lake_environment())
        full_check(args.incremental)
    else:
        scope = json.loads(args.scope.read_text()) if args.scope else affected_scope.discover(args.changed)
        scoped_check(scope)

"""Exercise check scheduling with external commands mocked at their call boundaries."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import runpy
import signal
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import call, patch

import portable
import strict_lake


class StrictSchedulingTests(unittest.TestCase):
    def test_audit_reports_the_lake_command_when_the_child_is_terminated(self):
        target = "OmegaChecks.Portable.Common"
        config = Path("/isolated/omega-isolated.toml")
        command = [*strict_lake.MATHLIB_LAKE, "-f", config, "build", "+" + target]
        script = strict_lake.ROOT / "src/OmegaChecks/check.py"
        log = StringIO()
        errors = StringIO()

        def execute(args, **kwargs):
            if args == ("lake", "build", "omegaAudit"):
                self.assertEqual(kwargs, {"cwd": strict_lake.ROOT, "text": True, "check": True})
                return subprocess.CompletedProcess(args, 0)
            self.assertEqual(args, command)
            self.assertEqual(kwargs, {"cwd": strict_lake.ROOT})
            self.assertIn(str(config), log.getvalue())
            self.assertIn("+" + target, log.getvalue())
            return subprocess.CompletedProcess(args, -signal.SIGTERM)

        with patch.object(sys, "argv", [str(script), "--library", target]), \
             patch.object(portable, "import_graph", return_value=({}, {target: set()})), \
             patch.object(portable, "output", return_value=json.dumps({"LEAN": "lean"})), \
             patch.object(strict_lake, "isolated_config", return_value=config), \
             patch.object(subprocess, "run", side_effect=execute) as run, \
             redirect_stdout(log), redirect_stderr(errors):
            with self.assertRaises(SystemExit) as raised:
                runpy.run_path(str(script), run_name="__main__")
        self.assertEqual(raised.exception.code, 143)
        self.assertEqual(run.call_count, 2)
        self.assertIn("SIGTERM", errors.getvalue())
        self.assertIn(str(config), errors.getvalue())

    def test_default_library_and_explicit_facets_keep_eligible_siblings(self):
        with patch.object(strict_lake, "byte_seed_object", return_value=Path("/native/byte_seed.o")):
            config = strict_lake.isolated_config()
        reference_name = tomllib.loads((strict_lake.MATHLIB / "lakefile.toml").read_text())["name"]
        package = "omegamath"
        roots = ["+OmegaMath", f"@{package}/+OmegaMath.Marked:olean", "src/OmegaMath/Nested.lean:olean"]
        graph = {
            "OmegaBuild.Commands": set(),
            "OmegaMath.Portable": set(),
            "OmegaMath.Marked": {"OmegaBuild.Commands"},
            "OmegaMath.Nested": {"OmegaMath.Marked"},
            "OmegaMath": {"OmegaMath.Portable", "OmegaMath.Nested"},
        }
        plan = {"mathlibOnly": {"OmegaMath": ["OmegaMath", "OmegaMath.Nested", "OmegaMath.Marked"],
                               "OmegaMath.Marked": ["OmegaMath.Marked"],
                               "OmegaMath.Nested": ["OmegaMath.Nested", "OmegaMath.Marked"]},
                "declarations": []}
        for args in (roots, []):
            with self.subTest(args=args), patch.object(strict_lake, "isolated_config", return_value=config), \
                 patch("check.audit_environment", return_value={"LEAN_PATH": "/official"}), \
                 patch.object(subprocess, "check_output") as output, patch.object(subprocess, "run") as run:
                def respond(command, **kwargs):
                    if command[0] == "git":
                        return "\0".join("src/" + name.replace(".", "/") + ".lean" for name in graph) + "\0"
                    if command[:3] == ("lean", "--deps-json", "--stdin"):
                        requested = [Path(p).relative_to(portable.SRC).with_suffix("") for p in kwargs["input"].splitlines()]
                        self.assertEqual(requested, [Path(*name.split(".")) for name in sorted(graph)])
                        return json.dumps({"imports": [{"errors": [], "result": {
                            "imports": [{"module": dep} for dep in graph[name]]
                        }} for name in sorted(graph)]})
                    if command[-1].endswith(":modules"):
                        return json.dumps([name for name in graph if name.startswith("OmegaMath")])
                    self.assertEqual(command[0], strict_lake.MATHLIB_BUILD / "bin/omegaBackendPlan")
                    self.assertEqual(set(command[2:]), set(graph) - {"OmegaBuild.Commands", "OmegaMath.Portable"})
                    return json.dumps(plan)

                def execute(command, **kwargs):
                    if command[-1].endswith(":lean"):
                        target = command[-1].removesuffix(":lean").rsplit("/", 1)[-1]
                        if target.startswith("+"):
                            source = portable.SRC / Path(*target[1:].split(".")).with_suffix(".lean")
                        else:
                            source = portable.ROOT / command[-1].removesuffix(":lean")
                        return subprocess.CompletedProcess(command, 0, stdout=str(source) + "\n")
                    prefix = [*strict_lake.MATHLIB_LAKE, "--no-build", "build"]
                    if command[:len(prefix)] == prefix:
                        self.assertEqual(command[len(prefix):], [
                            f"@{reference_name}/+OmegaMath.Marked:olean",
                            str(portable.ROOT / roots[2]),
                        ])
                        return subprocess.CompletedProcess(command, 3, stdout="", stderr="")
                    return subprocess.CompletedProcess(command, 0)

                output.side_effect = respond
                run.side_effect = execute
                with patch.object(Path, "is_file", return_value=True):
                    self.assertEqual(strict_lake.strict_build(args), 0)
                self.assertEqual(run.call_args_list.count(
                    call([*strict_lake.MATHLIB_LAKE, "-f", config, "build", "+OmegaMath.Portable"],
                         cwd=portable.ROOT)), 1)
                self.assertIn(call((*strict_lake.MATHLIB_LAKE, "build", "+OmegaMath"), cwd=portable.ROOT, text=True, check=True),
                              run.call_args_list)



class OfficialAxiomReportTests(unittest.TestCase):
    def setUp(self):
        self.workspace = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.pure = "OmegaChecks.Portable.Pure"
        self.hosted = "OmegaChecks.Portable.Hosted"
        basis = "OmegaMathlib.Test"
        graph = {
            basis: set(),
            self.pure: {basis},
            self.hosted: {basis},
            portable.CERTIFICATE: set(),
            portable.HOSTED_CERTIFICATE: set(),
            "OmegaChecks.InitCompiler": set(),
            "OmegaChecks.InitPort.Hosted": set(),
            "OmegaChecks.Portable.Exports": set(),
        }
        sources = {name: self.workspace / (name + ".lean") for name in graph}
        for path in sources.values():
            path.touch()
        self.report = self.workspace / ".lake/build/omega-checks/selected-official-axioms.json"
        self.enterContext(patch.multiple(
            portable, ROOT=self.workspace, MATHLIB=self.workspace, SRC=self.workspace,
        ))
        self.enterContext(patch.object(portable, "output", return_value="/compiler/bin/lean"))
        self.enterContext(patch.object(portable, "import_graph",
                                      side_effect=[(sources, graph), ({basis: sources[basis]}, {})]))
        self.enterContext(patch.object(portable, "reference_packages", return_value=set()))
        self.enterContext(patch.object(portable, "source_fingerprint", return_value=("unchanged",)))
        self.enterContext(patch.object(portable, "backend_artifacts", return_value="/artifacts"))
        self.enterContext(patch.object(portable, "backend_plan", return_value={"mathlibOnly": {}, "declarations": []}))
        self.enterContext(patch.object(portable, "host_modules", return_value={self.hosted}))
        self.enterContext(patch.object(portable, "foundation_files", return_value=[]))
        self.enterContext(patch.object(portable, "fingerprint", return_value="projection-key"))
        self.enterContext(patch.object(portable, "make_view"))
        self.enterContext(redirect_stdout(StringIO()))

    def check_reports(self, pure_rows, hosted_rows):
        groups = {"--consumer": pure_rows, "--hosted-consumer": hosted_rows}
        compared = []

        def execute(command, *, cwd, env, check):
            self.assertTrue(check)
            if command[0] == portable.AUDIT:
                compared.append(command[1])
                path = Path(env["OMEGA_OFFICIAL_AXIOM_REPORT"])
                path.write_text(json.dumps({"declarations": groups[command[1]]}))
            return subprocess.CompletedProcess(command, 0)

        with patch.object(subprocess, "run", side_effect=execute):
            portable.check([self.pure, self.hosted], "both", basis_roots=())
        self.assertEqual(compared, ["--consumer", "--hosted-consumer"])

    def test_same_name_from_different_modules_is_retained_and_sorted(self):
        hosted = {"name": "Shared.f.eq_1", "module": self.hosted, "axioms": ["propext"]}
        pure = {"name": "Shared.f.eq_1", "module": self.pure, "axioms": []}
        self.check_reports([pure], [hosted, pure])
        report = json.loads(self.report.read_text())
        self.assertEqual(report, {
            "backend": "mathlib",
            "consumerModules": [self.hosted, self.pure],
            "declarations": [hosted, pure],
            "mathlibOnly": {},
        })

    def test_conflicting_measurement_for_same_module_is_rejected(self):
        pure = {"name": "Shared.f.eq_1", "module": self.pure, "axioms": []}
        with self.assertRaisesRegex(RuntimeError, "inconsistent official axiom measurement"):
            self.check_reports([pure], [{**pure, "axioms": ["propext"]}])
        self.assertFalse(self.report.exists())


class ArtifactStagingTests(unittest.TestCase):
    def setUp(self):
        self.workspace = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.stage = self.workspace / "staged"
        self.lake = ["lake", "--packages", "host-overrides.json"]
        self.lean = "/compiler/bin/lean"
        self.environment = {"PATH": "/bin"}
        self.libraries = {"": self.workspace / "host/lib", "OmegaInit": self.workspace / "upstream/lib"}
        self.package = self.workspace / "mathlib/lib"
        self.syslib = self.workspace / "lean/lib"
        self.sources = {name: self.workspace / source for name, source in [
            ("Consumer.Root", "host/Consumer/Root.lean"),
            ("OmegaInit.Prelude", "upstream/strict/OmegaInit/Prelude.lean"),
        ]}
        self.expected = []
        self.staged = {}
        for name, source in self.sources.items():
            source.parent.mkdir(parents=True)
            source.touch()
            library = self.libraries.get(portable.root(name), self.libraries[""])
            relative = Path(*name.split("."))
            artifact = library / relative.with_suffix(".olean")
            artifact.parent.mkdir(parents=True)
            artifact.write_bytes(name.encode())
            artifact.with_suffix(".trace").write_text(json.dumps({"outputs": {"o": ["a1.olean"], "rs": "b2.ir.sig"}}))
            artifact.with_suffix(".ir.sig").write_bytes(b"intermediate")
            self.expected.extend([source, artifact])
            self.staged[self.stage / relative.with_suffix(".olean")] = "a1"
            self.staged[self.stage / relative.with_suffix(".ir.sig")] = "b2"
        self.mutate = False

    def output(self, command, **options):
        self.assertEqual(options["cwd"], self.workspace)
        self.assertTrue(options["text"])
        self.assertEqual(options["env"], self.environment)
        if command == (*self.lake, "env", "printenv", "LEAN_PATH"):
            return os.pathsep.join(map(str, [self.package, *self.libraries.values(), self.syslib])) + "\n"
        if command == (self.lean, "--print-libdir"):
            return str(self.syslib) + "\n"
        if command[:len(self.lake) + 1] == (*self.lake, "query"):
            self.assertEqual(command[len(self.lake) + 1:], (
                "+Consumer.Root:lean", "+Consumer.Root:olean", "+OmegaInit.Prelude:lean", "+OmegaInit.Prelude:olean",
            ))
            return "\n".join(map(str, self.expected)) + "\n"
        self.assertEqual(command, (self.lean, "--run", portable.SRC / "OmegaChecks/Portable/ArtifactHashes.lean"))
        self.assertEqual(options["input"].splitlines(), list(map(str, self.staged)))
        for path in self.staged:
            self.assertTrue(path.is_file(), path)
        if self.mutate:
            next(iter(self.staged)).write_bytes(b"replaced while hashing")
        return "\n".join(self.staged.values()) + "\n"

    def stage_artifacts(self, snapshots):
        return portable.stage_artifacts(self.lake, self.libraries, self.sources, self.stage, {self.package}, self.lean,
                                        self.environment, cwd=self.workspace, snapshots=snapshots)

    def test_staging_respects_host_and_upstream_owners_and_keeps_snapshot(self):
        snapshots = {}
        with patch.object(subprocess, "check_output", side_effect=self.output) as output:
            path = self.stage_artifacts(snapshots)
        self.assertEqual(path, os.pathsep.join(map(str, [self.stage, self.package, self.syslib])))
        self.assertEqual(snapshots, {self.stage: portable.artifact_snapshot(self.stage)})
        self.assertEqual(set(snapshots[self.stage]), set(self.staged))
        self.assertEqual((self.stage / "OmegaInit/Prelude.olean").read_bytes(), b"OmegaInit.Prelude")
        self.assertEqual(output.call_count, 4)

    def test_linked_source_and_shadowed_artifact_are_rejected(self):
        source = self.sources["OmegaInit.Prelude"]
        self.sources["OmegaInit.Prelude"] = link = source.with_name("link.lean")
        link.symlink_to(source)
        with patch.object(subprocess, "check_output", side_effect=self.output):
            with self.assertRaisesRegex(RuntimeError, "unexpected linked source or artifact for OmegaInit.Prelude"):
                self.stage_artifacts({})
        self.sources["OmegaInit.Prelude"] = source
        shadow = self.package / "OmegaInit/Prelude.olean"
        shadow.parent.mkdir(parents=True)
        shadow.touch()
        with patch.object(subprocess, "check_output", side_effect=self.output):
            with self.assertRaisesRegex(RuntimeError, "dependency shadows project module OmegaInit.Prelude"):
                self.stage_artifacts(None)

    def test_staging_rejects_wrong_owner_and_changes_during_digest(self):
        expected_source = self.expected[2]
        self.expected[2] = self.workspace / "unrelated.lean"
        with patch.object(subprocess, "check_output", side_effect=self.output):
            with self.assertRaisesRegex(RuntimeError, "unexpected source file or artifact"):
                self.stage_artifacts({})
            self.expected[2] = expected_source
            self.mutate = True
            with self.assertRaisesRegex(RuntimeError, "staged compiler artifacts changed"):
                self.stage_artifacts({})


    def test_backend_stages_forward_snapshots_and_protect_the_lake_projection(self):
        view = self.workspace / "projection"
        view.mkdir()
        (view / "OmegaInit.olean").write_bytes(b"projection")
        common = self.workspace / "common"
        snapshots = {view: portable.artifact_snapshot(view)}
        args = (self.sources, self.stage, {self.package}, self.lean, self.environment)
        with patch.object(portable, "ROOT", self.workspace), \
             patch.object(portable, "lake_layout", return_value=(self.lake, self.libraries[""])) as layout, \
             patch.object(portable, "stage_artifacts", return_value=str(self.stage)) as stage:
            portable.backend_artifacts(False, *args, common, snapshots=snapshots)
            layout.assert_called_once_with(False, common, hosted=None)
            self.assertIs(stage.call_args.kwargs["snapshots"], snapshots)

            def changed_projection(*args, **kwargs):
                self.assertIs(kwargs["snapshots"], snapshots)
                hosted_lib, key = layout.call_args.kwargs["hosted"]
                self.assertEqual(key, "projection-key")
                self.assertEqual((hosted_lib / "OmegaInit.olean").read_bytes(), b"projection")
                (hosted_lib / "OmegaInit.olean").write_bytes(b"changed while Lake compiled")
                return str(self.stage)

            stage.side_effect = changed_projection
            with self.assertRaisesRegex(RuntimeError, "hosted projection changed during Lake compilation"):
                portable.backend_artifacts(True, *args, snapshots=snapshots, hosted=(view, "projection-key"))
            self.assertEqual((view / "OmegaInit.olean").read_bytes(), b"projection")


class FoundationLayoutTests(unittest.TestCase):
    def test_generated_descriptors_keep_every_source_under_the_upstream_checkout(self):
        root = strict_lake.ROOT
        temporary = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        project = temporary / "upstream"
        external = temporary / "consumer"
        external.mkdir()
        comparison = project / "checks/mathlib"
        for file in ("lakefile.toml", "checks/mathlib/lakefile.toml"):
            target = project / file
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes((root / file).read_bytes())
        official = tomllib.loads((comparison / "lakefile.toml").read_text())
        modes = [
            ("reference", strict_lake.reference_config, None, comparison / ".lake/build"),
            ("isolated", strict_lake.isolated_config, project / "strict", project / strict_lake.BUILD),
            ("strict", strict_lake.strict_config, project / "strict", project / strict_lake.BUILD),
            ("common", lambda: strict_lake.lake_layout(False, project / ".lake/omega-common-src")[0][-1],
             project / ".lake/omega-common-src", project / ".lake/build/omega-common"),
        ]
        with patch.object(strict_lake, "ROOT", project), \
             patch.object(strict_lake, "byte_seed_object", return_value=Path("/native/byte_seed.o")), \
             patch("hosted.cached_view", return_value=project / ".lake/hosted"):
            for label, generate, basis, build in modes:
                with self.subTest(mode=label):
                    config = generate()
                    overlay = tomllib.loads(config.read_text())
                    self.assertFalse(overlay["preferReleaseBuild"])
                    self.assertEqual(overlay["buildDir"], str(build))
                    self.assertEqual(overlay["require"], official["require"])
                    for key in ("lean_lib", "lean_exe"):
                        originals = {item["name"]: item for item in official[key]}
                        actual = {item["name"]: item for item in overlay[key]}
                        self.assertEqual(actual.keys(), originals.keys())
                        for name, original in originals.items():
                            path = Path(actual[name]["srcDir"])
                            self.assertTrue(path.is_absolute(), (label, key, name, path))
                            expected = (basis if basis is not None and name in portable.BASIS
                                        else (comparison / original["srcDir"]).resolve())
                            self.assertEqual((external / path).resolve(), expected, (label, key, name))
                    kernel = next(lib for lib in overlay["lean_lib"] if lib["name"] == "OmegaInit")
                    self.assertEqual(kernel.get("plugins"),
                                     ["OmegaChecks.InitCompiler:shared"] if label in {"isolated", "strict"} else None)


if __name__ == "__main__":
    unittest.main()

"""Exercise check scheduling with external commands mocked at their call boundaries."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import tomllib
import unittest
from unittest.mock import call, patch

import portable
import strict_lake


class StrictSchedulingTests(unittest.TestCase):
    def test_default_library_and_explicit_facets_keep_eligible_siblings(self):
        config = strict_lake.strict_config()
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
            with self.subTest(args=args), patch.object(strict_lake, "strict_config", return_value=config), \
                 patch("check.audit_environment", return_value={"LEAN_PATH": "/official"}), \
                 patch.object(subprocess, "check_output") as output, patch.object(subprocess, "run") as run, \
                 patch.object(subprocess, "call", return_value=0) as build:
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
                build.assert_called_once_with([*strict_lake.MATHLIB_LAKE, "-f", config, "build", "+OmegaMath.Portable"],
                                              cwd=portable.ROOT)
                self.assertIn(call((*strict_lake.MATHLIB_LAKE, "build", "+OmegaMath"), cwd=portable.ROOT, text=True, check=True),
                              run.call_args_list)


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


class FoundationLayoutTests(unittest.TestCase):
    def test_strict_and_common_disable_official_release_archives(self):
        root = strict_lake.ROOT
        official = tomllib.loads((strict_lake.MATHLIB / "lakefile.toml").read_text())
        project = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for file in ("lakefile.toml", "checks/mathlib/lakefile.toml"):
            target = project / file
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes((root / file).read_bytes())
        with patch.object(strict_lake, "ROOT", project):
            for source_dir, build_dir, label in [
                ("strict", strict_lake.BUILD, "strict"),
                (".lake/omega-common-src", ".lake/build/omega-common", "common"),
            ]:
                with self.subTest(label=label):
                    config = strict_lake.foundation_config(source_dir, build_dir, label)
                    overlay = tomllib.loads(config.read_text())
                    self.assertFalse(overlay["preferReleaseBuild"])
                    self.assertEqual(overlay["buildDir"], str(project / build_dir))
                    self.assertEqual(overlay["require"], official["require"])
                    basis = {lib["name"]: lib for lib in overlay["lean_lib"] if lib["name"] in portable.BASIS}
                    self.assertTrue(all(lib["srcDir"] == str(project / source_dir) for lib in basis.values()))
                    self.assertEqual(basis["OmegaInit"].get("plugins"),
                                     ["OmegaChecks.InitCompiler:shared"] if label == "strict" else None)


if __name__ == "__main__":
    unittest.main()

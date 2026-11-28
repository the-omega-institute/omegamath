"""Verify the planner command and its interpretation of official artifacts."""
import json
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

import portable


class BackendPlanTests(unittest.TestCase):
    modules = ["Consumer.Factorial", "Consumer.Square"]
    report = {
        "mathlibOnly": {"Consumer.Factorial": ["Consumer.Factorial", "Library.Factorial"]},
        "declarations": [{"name": "usesChoice", "module": "Consumer.Factorial", "axioms": ["Classical.choice"]}],
    }

    def test_compiled_and_prepared_selectors_return_the_same_plan(self):
        env = {"PATH": "/bin"}
        search = "/consumer:/omegamath"
        with patch.object(subprocess, "run") as build, \
             patch.object(subprocess, "check_output", return_value=json.dumps(self.report)) as output:
            self.assertEqual(portable.backend_plan(search, self.modules, env), self.report)
            build.assert_called_once_with(["lake", "build", "omegaBackendPlan"], cwd=portable.ROOT, env=env,
                                          check=True)
            output.assert_called_once_with((portable.ROOT / ".lake/build/bin/omegaBackendPlan", search, *self.modules),
                                           cwd=portable.ROOT, text=True, env=env)
            build.reset_mock()
            output.reset_mock()
            self.assertEqual(portable.backend_plan(search, self.modules, env, prepared=True), self.report)
            build.assert_not_called()
            output.assert_called_once_with(
                ("lean", "--stdin", "--run", "OmegaBackendPlan.lean", search, *self.modules),
                cwd=portable.ROOT, env={**env, "LEAN_PATH": search}, input="import OmegaBuild.Plan\n", text=True)

    def test_external_workspace_builds_the_package_qualified_planner(self):
        cwd = Path("/host")
        lake = ["lake", "--packages", "overrides.json"]
        with patch.object(subprocess, "run") as build, \
             patch.object(subprocess, "check_output", return_value=json.dumps(self.report)) as output:
            self.assertEqual(portable.backend_plan("/official", self.modules, {}, lake=lake, cwd=cwd), self.report)
            build.assert_called_once_with([*lake, "build", "@omegamath/omegaBackendPlan"], cwd=cwd, env={}, check=True)
            output.assert_called_once_with(
                (portable.ROOT / ".lake/build/bin/omegaBackendPlan", "/official", *self.modules),
                cwd=cwd, text=True, env={})

    def test_bad_chains_unknown_modules_and_basis_opt_out_fail(self):
        for module, reason, message in [
            ("Consumer.Square", ["Library.Wrong"], "invalid backend restriction"),
            ("Consumer.Unrelated", ["Consumer.Unrelated"], "invalid backend restriction"),
            ("OmegaInit.Prelude", ["OmegaInit.Prelude"], "strict foundation cannot opt out"),
        ]:
            with self.subTest(module=module), patch.object(subprocess, "run"), \
                 patch.object(subprocess, "check_output",
                              return_value=json.dumps({"mathlibOnly": {module: reason}, "declarations": []})):
                with self.assertRaisesRegex(RuntimeError, message):
                    portable.backend_plan("/official", ["Consumer.Square", "OmegaInit.Prelude"])

    def test_empty_selection_skips_commands_and_selector_failure_propagates(self):
        error = subprocess.CalledProcessError(2, "omegaBackendPlan", stderr="missing .olean")
        with patch.object(subprocess, "run") as build, \
             patch.object(subprocess, "check_output", side_effect=error) as output:
            self.assertEqual(portable.backend_plan("/official", []), {"mathlibOnly": {}, "declarations": []})
            build.assert_not_called()
            output.assert_not_called()
            with self.assertRaises(subprocess.CalledProcessError) as raised:
                portable.backend_plan("/official", self.modules)
            self.assertEqual(raised.exception.stderr, "missing .olean")


if __name__ == "__main__":
    unittest.main()

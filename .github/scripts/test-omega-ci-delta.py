"""GitHub range and check selection fixtures."""

import importlib.util
from pathlib import Path
import subprocess
import unittest
from unittest.mock import call, patch


spec = importlib.util.spec_from_file_location("delta", Path(__file__).with_name("omega-ci-delta.py"))
delta = importlib.util.module_from_spec(spec)
spec.loader.exec_module(delta)

CANDIDATE, BASE, HEAD, BEFORE = (digit * 40 for digit in "1234")
RENAMED = b"src/OmegaMath/New.lean\0src/OmegaMath/Old.lean\0"


def result(*args, stdout=b"", code=0):
    return subprocess.CompletedProcess(["git", *args], code, stdout)


class RangeTests(unittest.TestCase):
    def setUp(self):
        self.git = self.enterContext(patch.object(delta.subprocess, "run"))
        self.checked_out = result("rev-parse", stdout=(CANDIDATE + "\n").encode())

    def test_pr_compares_merge_tree_to_first_parent_and_keeps_both_rename_paths(self):
        self.git.side_effect = [
            self.checked_out,
            result("rev-list", stdout=f"{CANDIDATE} {BASE} {HEAD}\n".encode()),
            result("diff", stdout=RENAMED),
        ]
        payload = {"pull_request": {"head": {"sha": HEAD}}}
        self.assertEqual(delta.scope("pull_request", payload, CANDIDATE), (BASE, RENAMED))
        self.assertEqual(self.git.call_args_list, [
            call(["git", "rev-parse", "--verify", "HEAD"], check=True, stdout=subprocess.PIPE),
            call(["git", "rev-list", "--parents", "-n", "1", CANDIDATE], check=True, stdout=subprocess.PIPE),
            call(["git", "diff", "--no-renames", "--name-only", "-z", BASE, CANDIDATE, "--"],
                 check=True, stdout=subprocess.PIPE),
        ])

    def test_pr_refuses_a_nonmerge_or_wrong_event_head(self):
        for parents in [BASE, f"{BASE} {BEFORE}", f"{BASE} {HEAD} {BEFORE}"]:
            with self.subTest(parents=parents):
                self.git.side_effect = [self.checked_out, result("rev-list", stdout=f"{CANDIDATE} {parents}\n".encode())]
                with self.assertRaisesRegex(ValueError, "event PR head"):
                    delta.scope("pull_request", {"pull_request": {"head": {"sha": HEAD}}}, CANDIDATE)

    def test_push_compares_event_before_and_after_across_multiple_commits(self):
        self.git.side_effect = [self.checked_out, result("cat-file"), result("diff", stdout=RENAMED)]
        payload = {"before": BEFORE, "after": CANDIDATE}
        self.assertEqual(delta.scope("push", payload, CANDIDATE), (BEFORE, RENAMED))
        self.assertEqual(self.git.call_args.args[0][-3:], [BEFORE, CANDIDATE, "--"])
        self.assertEqual(self.git.call_count, 3)

    def test_unreachable_push_before_is_fetched_by_immutable_oid(self):
        self.git.side_effect = [
            self.checked_out, result("cat-file", code=1), result("fetch"), result("diff")
        ]
        self.assertEqual(delta.scope("push", {"before": BEFORE, "after": CANDIDATE}, CANDIDATE), (BEFORE, b""))
        self.assertEqual(self.git.call_args_list[2],
                         call(["git", "fetch", "--no-tags", "--no-write-fetch-head", "origin", BEFORE],
                              check=True, stdout=subprocess.PIPE))

    def test_manual_validation_uses_the_exact_checkout_and_selects_full(self):
        self.git.return_value = self.checked_out
        base, changed = delta.scope("workflow_dispatch", {}, CANDIDATE)
        self.assertEqual(delta.select(base, changed), {"full": True, "lean": True, "public": True, "ci-tests": True})
        with self.assertRaisesRegex(ValueError, "differs from the GitHub candidate"):
            delta.scope("workflow_dispatch", {}, HEAD)
        self.assertEqual(self.git.call_count, 2)

    def test_new_branch_without_before_has_no_delta(self):
        self.git.return_value = self.checked_out
        self.assertEqual(delta.scope("push", {"before": "0" * 40, "after": CANDIDATE}, CANDIDATE), (None, b""))
        self.git.assert_called_once()

    def test_mismatched_checkout_and_push_after_fail_before_diff(self):
        self.git.return_value = self.checked_out
        with self.assertRaisesRegex(ValueError, "differs from the GitHub candidate"):
            delta.scope("push", {}, HEAD)
        with self.assertRaisesRegex(ValueError, "differs from push after"):
            delta.scope("push", {"before": BASE, "after": HEAD}, CANDIDATE)
        self.assertEqual(self.git.call_count, 2)

    def test_noninitial_push_requires_a_real_before_oid(self):
        self.git.return_value = self.checked_out
        with self.assertRaisesRegex(ValueError, "full Git commit ID"):
            delta.scope("push", {"before": "origin/dev", "after": CANDIDATE}, CANDIDATE)
        self.git.assert_called_once()


class SelectionTests(unittest.TestCase):
    def test_initial_installation_and_ci_recipe_changes_select_full_validation(self):
        with patch.object(delta, "git") as git:
            for base, changed in [(None, b""), (BASE, b".github/workflows/check.yml\0")]:
                with self.subTest(base=base, changed=changed):
                    self.assertEqual(delta.select(base, changed), {"full": True, "lean": True, "public": True, "ci-tests": True})
            git.assert_not_called()
            git.return_value = result("ls-tree", stdout=b"")
            self.assertEqual(delta.select(BASE, b""), {"full": True, "lean": True, "public": True, "ci-tests": True})
            git.assert_called_once_with("ls-tree", BASE, "--", delta.CHECKER)

    def test_comparison_inputs_require_full_comparison(self):
        with patch.object(delta, "git", return_value=result("ls-tree", stdout=b"checker")):
            for path in [
                b"checks/mathlib/src/OmegaMathlib.lean",
                b"checks/mathlib/src/OmegaMathlib/Data/Nat/Fib/Basic.lean",
                b"checks/mathlib/lakefile.toml",
                b"checks/mathlib/lake-manifest.json",
                b"checks/mathlib/lean-toolchain",
            ]:
                with self.subTest(path=path):
                    self.assertEqual(delta.select(BASE, path + b"\0"),
                                     {"full": True, "lean": True, "public": False, "ci-tests": False})

    def test_release_changes_exercise_public_build_without_comparison(self):
        with patch.object(delta, "git", return_value=result("ls-tree", stdout=b"checker")):
            for path in [b".github/workflows/release.yml", b".github/scripts/omegamath-release-build.sh"]:
                with self.subTest(path=path):
                    self.assertEqual(delta.select(BASE, path + b"\0"),
                                     {"full": False, "lean": False, "public": True, "ci-tests": True})

    def test_later_changes_select_the_affected_checks(self):
        with patch.object(delta, "git", return_value=result("ls-tree", stdout=b"checker")):
            for changed, lean, public, ci_tests in [
                (RENAMED, True, True, False),
                (b"strict/OmegaInit/Prelude.lean\0", True, False, False),
                (b"src/OmegaChecks/InitPort/build.py\0", True, False, False),
                (b"lake-manifest.json\0", True, True, False),
                (b".github/scripts/omega-audit-results.py\0", False, False, True),
                (b"src/README.md\0README.md\0", False, False, False),
                (b"checks/mathlib/README.md\0", False, False, False),
                (b"", False, False, False),
            ]:
                with self.subTest(changed=changed):
                    self.assertEqual(delta.select(BASE, changed),
                                     {"full": False, "lean": lean, "public": public, "ci-tests": ci_tests})


if __name__ == "__main__":
    unittest.main()

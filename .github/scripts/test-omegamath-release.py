"""Release admission must bind the full check to its source run and attempt."""

import importlib
import unittest
from unittest.mock import call, patch


release = importlib.import_module("omegamath-release")
SOURCE = "a" * 40
RUN = 45
ATTEMPT = 2


class GateTests(unittest.TestCase):
    def setUp(self):
        self.run = {
            "id": RUN, "run_attempt": ATTEMPT, "path": ".github/workflows/check.yml",
            "head_branch": "dev", "head_sha": SOURCE, "status": "completed",
            "conclusion": "success", "event": "push",
        }
        self.step = {"name": "Run full Omega check", "status": "completed", "conclusion": "success"}
        self.job = {
            "name": "Omega check (push)", "run_id": RUN, "run_attempt": ATTEMPT,
            "head_sha": SOURCE, "status": "completed", "conclusion": "success",
            "steps": [self.step],
        }

    def check(self):
        with patch.object(release, "api", side_effect=[self.run, [{"jobs": [self.job]}]]) as api:
            release.gate(SOURCE, RUN, ATTEMPT)
        self.assertEqual(api.call_args_list, [
            call("actions/runs/45/attempts/2"),
            call("actions/runs/45/attempts/2/jobs?per_page=100", "--paginate", "--slurp"),
        ])

    def test_both_publication_events(self):
        for event in ("push", "workflow_dispatch"):
            with self.subTest(event=event):
                self.run["event"] = event
                self.job["name"] = f"Omega check ({event})"
                self.check()

    def test_pr_job_cannot_substitute_for_push_check(self):
        self.job["name"] = "check"
        with self.assertRaisesRegex(ValueError, "Expected one"):
            self.check()

    def test_successful_scoped_job_does_not_admit_release(self):
        self.step["conclusion"] = "skipped"
        with self.assertRaisesRegex(ValueError, "Run full Omega check must succeed"):
            self.check()

    def test_job_from_another_attempt_is_rejected(self):
        self.job["run_attempt"] = 1
        with self.assertRaisesRegex(ValueError, "Run full Omega check must succeed"):
            self.check()


if __name__ == "__main__":
    unittest.main()

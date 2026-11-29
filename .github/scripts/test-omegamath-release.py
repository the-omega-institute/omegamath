"""Exercise the independent CI gate and byte-identical RC promotion."""

import importlib
from pathlib import Path
import tempfile
import unittest
from unittest.mock import call, patch


release = importlib.import_module("omegamath-release")
SOURCE = "a" * 40
RUN = 45
ATTEMPT = 2


class ReleaseInputTests(unittest.TestCase):
    def test_dev_may_advance_after_source_admission(self):
        head = "b" * 40
        env = {"RELEASE_TAG": "v0.2.1-rc.1", "SOURCE_SHA": SOURCE, "CI_RUN": str(RUN),
               "CI_ATTEMPT": str(ATTEMPT), "GITHUB_REF": "refs/heads/dev",
               "GITHUB_SHA": head, "GITHUB_REPOSITORY": release.REPO}
        with patch.dict(release.os.environ, env, clear=True), \
             patch.object(release.subprocess, "run") as fetch, \
             patch.object(release.subprocess, "check_output", side_effect=[
                 head, 'version = "0.2.1"', "leanprover/lean4:v4.35.0"]) as read:
            self.assertEqual(release.read_inputs()[1], SOURCE)
            fetch.assert_called_once_with(["git", "fetch", "--no-tags", "--depth=1", "origin", SOURCE], check=True)
            self.assertEqual(read.call_args_list[-2:], [
                call(["git", "show", SOURCE + ":lakefile.toml"], text=True),
                call(["git", "show", SOURCE + ":lean-toolchain"], text=True)])
        env.update(CANDIDATE_TAG="v0.2.1-rc.1", GITHUB_REF="refs/tags/v0.2.1-rc.1", RELEASE_TAG="v0.2.1")
        with patch.dict(release.os.environ, env, clear=True), \
             patch.object(release.subprocess, "check_output", return_value=head), \
             self.assertRaisesRegex(ValueError, "selected RC"):
            release.read_inputs()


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

    def test_run_from_another_source_is_rejected(self):
        self.run["head_sha"] = "b" * 40
        with self.assertRaisesRegex(ValueError, "Independent CI attempt mismatch"):
            self.check()

    def test_jobs_from_another_source_are_rejected(self):
        self.job["head_sha"] = "b" * 40
        with self.assertRaisesRegex(ValueError, "Run full Omega check must succeed"):
            self.check()

    def test_job_from_another_attempt_is_rejected(self):
        self.job["run_attempt"] = 1
        with self.assertRaisesRegex(ValueError, "Run full Omega check must succeed"):
            self.check()


class PromotionTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.candidate = "v0.1.0-rc.1"
        self.toolchain = "leanprover/lean4:v4.35.0"
        self.preview = self.root / "preview"
        self.preview.mkdir()
        self.archives = {
            "omegamath-aarch64-unknown-linux-gnu.tar.gz": b"linux archive",
        }
        for name, data in self.archives.items():
            (self.preview / name).write_bytes(data)
        self.assets = release.prepare_assets(self.preview, SOURCE, RUN, ATTEMPT, "", self.toolchain)
        self.published = {
            "tag_name": self.candidate, "draft": False, "prerelease": True,
            "assets": [{"name": name, "digest": digest} for name, digest in self.assets.items()],
        }
        self.promoted = self.root / "promoted"

    def promote(self, *, attempt=ATTEMPT, altered_archive=None):
        def download(args, *, check):
            self.assertTrue(check)
            self.assertEqual(args, ["gh", "release", "download", self.candidate, "--repo", release.REPO,
                                    "--dir", str(self.promoted)])
            for asset in self.preview.iterdir():
                payload = b"altered" if asset.name == altered_archive else asset.read_bytes()
                (self.promoted / asset.name).write_bytes(payload)

        with (patch.object(release, "api", return_value=self.published) as api,
              patch.object(release, "tag_commit", return_value=SOURCE),
              patch.object(release.subprocess, "run", side_effect=download)):
            digests = release.prepare_assets(self.promoted, SOURCE, RUN, attempt, self.candidate, self.toolchain)
        api.assert_called_once_with(f"releases/tags/{self.candidate}")
        return digests

    def test_rc_requires_exactly_the_linux_arm64_archive(self):
        linux = next(iter(self.archives))
        macos = "omegamath-arm64-apple-darwin24.6.0.tar.gz"
        for names in (set(), {macos}, {linux, macos}, {"omegamath-x86_64-unknown-linux-gnu.tar.gz"}):
            with self.subTest(names=names), self.assertRaisesRegex(ValueError, "Linux arm64"):
                release.archive_names(names)

    def test_stable_keeps_archive_and_manifest_byte_for_byte(self):
        self.assertEqual(self.promote(), self.assets)
        for asset in self.preview.iterdir():
            self.assertEqual((self.promoted / asset.name).read_bytes(), asset.read_bytes())

    def test_changed_archive_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Downloaded bytes differ"):
            self.promote(altered_archive=next(iter(self.archives)))

    def test_different_ci_attempt_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Source or CI pin differs"):
            self.promote(attempt=ATTEMPT + 1)


if __name__ == "__main__":
    unittest.main()

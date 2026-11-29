#!/usr/bin/env python3

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib


REPO = "the-omega-institute/omegamath"
ARCHIVE = "omegamath-aarch64-unknown-linux-gnu.tar.gz"
MANIFEST = "omegamath-release.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def api(path, *args):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/{path}", *args]))


def read_inputs():
    tag = os.environ["RELEASE_TAG"]
    source = os.environ["SOURCE_SHA"]
    run, attempt = (int(os.environ[key]) for key in ("CI_RUN", "CI_ATTEMPT"))
    candidate = os.environ.get("CANDIDATE_TAG", "")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    ref = os.environ["GITHUB_REF"]
    require(os.environ["GITHUB_REPOSITORY"].lower() == REPO
            and re.fullmatch(r"[0-9a-f]{40}", source) and head == os.environ["GITHUB_SHA"]
            and run > 0 and attempt > 0, "Invalid workflow checkout, source SHA or CI run identity.")
    if candidate:
        require(ref == f"refs/tags/{candidate}" and head == source,
                "Promote from the selected RC tag at the verified source.")
    else:
        require(ref == "refs/heads/dev", "Dispatch the RC from dev.")
    if source != head:
        # Only read metadata here. The build job checks out and executes the
        # candidate after the gate verifies its successful dev CI attempt.
        subprocess.run(["git", "fetch", "--no-tags", "--depth=1", "origin", source], check=True)
    config = subprocess.check_output(["git", "show", f"{source}:lakefile.toml"], text=True)
    version = tomllib.loads(config)["version"]
    require(re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version), f"Expected a base version in lakefile.toml, got {version}.")
    stable_tag = f"v{version}"
    preview_tag = re.compile(rf"{re.escape(stable_tag)}-rc\.[1-9][0-9]*")
    if candidate:
        require(tag == stable_tag and preview_tag.fullmatch(candidate),
                f"Expected {stable_tag} with an RC of the same version.")
    else:
        require(preview_tag.fullmatch(tag), f"Expected a {stable_tag}-rc.N tag.")
    toolchain = subprocess.check_output(["git", "show", f"{source}:lean-toolchain"], text=True).strip()
    require(toolchain, "lean-toolchain is empty.")
    return tag, source, run, attempt, candidate, toolchain


def gate(source, run, attempt):
    result = api(f"actions/runs/{run}/attempts/{attempt}")
    expected = {
        "id": run,
        "run_attempt": attempt,
        "path": ".github/workflows/check.yml",
        "head_branch": "dev",
        "head_sha": source,
        "status": "completed",
        "conclusion": "success",
    }
    actual = {field: result.get(field) for field in expected}
    require(actual == expected, f"Independent CI attempt mismatch. Expected {expected}, got {actual}.")
    require(result.get("event") in ("push", "workflow_dispatch"), "Expected a dev push or manual check run.")
    job_name = f"Omega check ({result['event']})"
    pages = api(f"actions/runs/{run}/attempts/{attempt}/jobs?per_page=100", "--paginate", "--slurp")
    jobs = [job for page in pages for job in page["jobs"] if job["name"] == job_name]
    require(len(jobs) == 1, f"Expected one {job_name} job in run {run}, attempt {attempt}.")
    job = jobs[0]
    steps = [step for step in job["steps"] if step["name"] == "Run full Omega check"]
    require(
        job["run_id"] == run and job["run_attempt"] == attempt and job["head_sha"] == source
        and job["status"] == "completed" and job["conclusion"] == "success"
        and len(steps) == 1 and steps[0]["status"] == "completed" and steps[0]["conclusion"] == "success",
        f"Run full Omega check must succeed in run {run}, attempt {attempt}. Observed {steps}.",
    )
    print(f"Verified full Omega check in run {run}, attempt {attempt}, source {source}.")


def tag_commit(tag):
    matches = api(f"git/matching-refs/tags/{tag}")
    obj = next((match["object"] for match in matches if match["ref"] == f"refs/tags/{tag}"), None)
    if obj is None:
        return None
    while obj["type"] == "tag":
        obj = api(f"git/tags/{obj['sha']}")["object"]
    require(obj["type"] == "commit", f"{tag} does not point to a commit.")
    return obj["sha"]


def file_digest(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return f"sha256:{digest.hexdigest()}"


def release_assets(release):
    return {asset["name"]: asset.get("digest") for asset in release["assets"]}


def verify_published(release, tag, source, assets, *, preview):
    require(
        release["tag_name"] == tag
        and release["draft"] is False
        and release["prerelease"] is preview
        and tag_commit(tag) == source
        and release_assets(release) == assets,
        f"Published release {tag} differs from the requested source or assets.",
    )


def archive_names(names):
    archives = names - {MANIFEST}
    require(archives == {ARCHIVE}, f"Expected the Linux arm64 Lake archive {ARCHIVE}, got {sorted(archives)}.")
    return [ARCHIVE]


def prepare_assets(directory, source, run, attempt, candidate, toolchain):
    if candidate:
        rc = api(f"releases/tags/{candidate}")
        rc_assets = release_assets(rc)
        require(MANIFEST in rc_assets, f"Missing manifest for {candidate}.")
        archive_names(set(rc_assets))
        verify_published(rc, candidate, source, rc_assets, preview=True)
        directory.mkdir()
        subprocess.run(["gh", "release", "download", candidate, "--repo", REPO, "--dir", str(directory)], check=True)

    archives = archive_names({path.name for path in directory.iterdir()})
    manifest = {
        "repository": REPO,
        "source": source,
        "toolchain": toolchain,
        "ci_run": run,
        "ci_attempt": attempt,
        "assets": {name: file_digest(directory / name) for name in archives},
    }
    manifest_path = directory / MANIFEST
    if not candidate:
        manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")

    assets = {**manifest["assets"], MANIFEST: file_digest(manifest_path)}
    if candidate:
        require(assets == rc_assets, f"Downloaded bytes differ from the published {candidate} digests.")
        require(json.loads(manifest_path.read_text()) == manifest, f"Source or CI pin differs from {candidate}.")
    return assets


def publish(directory, tag, source, run, attempt, candidate, toolchain):
    preview = not candidate
    require(tag_commit(tag) in (None, source), f"{tag} already points to another commit.")
    assets = prepare_assets(directory, source, run, attempt, candidate, toolchain)
    pages = api("releases?per_page=100", "--paginate", "--slurp")
    releases = [release for page in pages for release in page if release["tag_name"] == tag]
    require(len(releases) <= 1, f"Multiple releases found for {tag}.")
    if releases:
        release = releases[0]
        if release["draft"] is False:
            verify_published(release, tag, source, assets, preview=preview)
            print(f"Verified existing release {release['html_url']}")
            return
    else:
        body = (
            f"Source commit: {source}\n"
            f"CI attempt: https://github.com/{REPO}/actions/runs/{run}/attempts/{attempt}\n"
            f"Lean toolchain: {toolchain}\n\n"
            f"See {MANIFEST} for archive SHA-256 digests."
        )
        release = api(
            "releases", "--method", "POST", "-f", f"tag_name={tag}",
            "-f", f"target_commitish={source}", "-f", f"name={tag}", "-f", f"body={body}",
            "-F", "draft=true", "-F", f"prerelease={str(preview).lower()}",
        )
    require(
        release["target_commitish"] == source and release["prerelease"] is preview,
        f"Draft {tag} has a different source or release type.",
    )

    existing = release_assets(release)
    require(
        all(name in assets and assets[name] == digest for name, digest in existing.items()),
        f"Draft {tag} contains unexpected assets or different bytes.",
    )
    missing = [str(directory / name) for name in assets if name not in existing]
    if missing:
        subprocess.run(["gh", "release", "upload", tag, "--repo", REPO, *missing], check=True)

    endpoint = f"releases/{release['id']}"
    draft = api(endpoint)
    require(
        draft["draft"] is True
        and draft["tag_name"] == tag
        and draft["target_commitish"] == source
        and draft["prerelease"] is preview
        and release_assets(draft) == assets
        and tag_commit(tag) in (None, source),
        f"Draft {tag} or its tag changed before publication.",
    )
    api(endpoint, "--method", "PATCH", "-F", "draft=false")
    published = api(endpoint)
    verify_published(published, tag, source, assets, preview=preview)
    print(f"Verified release {published['html_url']}")


def main():
    parser = argparse.ArgumentParser(description="Validate or publish an OmegaMath release.")
    commands = parser.add_subparsers(dest="operation", required=True)
    commands.add_parser("gate")
    commands.add_parser("publish").add_argument("directory", type=Path)
    args = parser.parse_args()
    tag, source, run, attempt, candidate, toolchain = read_inputs()
    if args.operation == "gate":
        gate(source, run, attempt)
    else:
        publish(args.directory, tag, source, run, attempt, candidate, toolchain)


if __name__ == "__main__":
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"OmegaMath release: {error}", file=sys.stderr)
        sys.exit(1)

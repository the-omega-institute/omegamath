"""Verify the GitHub candidate and write its NUL-separated changed paths."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess


CHECKER = "src/OmegaChecks/check.py"
CI_INPUTS = {b".github/workflows/check.yml", b".github/scripts/omega-ci-delta.py"}
CI_TESTS = CI_INPUTS | {
    b".github/scripts/test-omega-ci-delta.py",
    b".github/scripts/omega-audit-results.py",
    b".github/scripts/test-omega-audit-results.py",
    b".github/scripts/omegamath-release.py",
    b".github/scripts/test-omegamath-release.py",
}
LEAN_INPUTS = {b"lean-toolchain", b"lake-manifest.json", b"lakefile.toml"}


def oid(value):
    if not isinstance(value, str) or not re.fullmatch(r"[a-f0-9]{40}", value):
        raise ValueError(f"expected a full Git commit ID, got {value!r}")
    return value


def git(*args, check=True):
    return subprocess.run(["git", *args], check=check, stdout=subprocess.PIPE)


def scope(event, payload, candidate):
    candidate = oid(candidate)
    if git("rev-parse", "--verify", "HEAD").stdout.decode().strip() != candidate:
        raise ValueError("checked out HEAD differs from the GitHub candidate")

    if event == "workflow_dispatch":
        return None, b""
    if event == "pull_request":
        ancestry = git("rev-list", "--parents", "-n", "1", candidate).stdout.decode().split()
        head = oid(payload["pull_request"]["head"]["sha"])
        if len(ancestry) != 3 or ancestry[0] != candidate or ancestry[2] != head:
            raise ValueError("candidate must be a two-parent merge with the event PR head as second parent")
        base = oid(ancestry[1])
    elif event == "push":
        if oid(payload["after"]) != candidate:
            raise ValueError("checked out candidate differs from push after")
        base = oid(payload["before"])
        if base == "0" * 40:
            return None, b""
        if git("cat-file", "-e", f"{base}^{{commit}}", check=False).returncode:
            # A force-push can leave the previous endpoint outside all fetched refs.
            git("fetch", "--no-tags", "--no-write-fetch-head", "origin", base)
    else:
        raise ValueError(f"unsupported check event {event!r}")

    return base, git("diff", "--no-renames", "--name-only", "-z", base, candidate, "--").stdout


def select(base, changed):
    paths = set(changed.split(b"\0"))
    full = (base is None or bool(paths & CI_INPUTS)
            or git("ls-tree", base, "--", CHECKER).stdout == b"")
    needs_lean = full or bool(paths & LEAN_INPUTS) or any(
        (path.startswith((b"src/", b"strict/")) and path.endswith(b".lean"))
        or (path.startswith(b"src/OmegaChecks/") and path.endswith(b".py"))
        for path in paths
    )
    return {"full": full, "lean": needs_lean, "ci-tests": full or bool(paths & CI_TESTS)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("changed_paths", type=Path)
    args = parser.parse_args()
    try:
        payload = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
        candidate = os.environ["GITHUB_SHA"]
        base, changed = scope(os.environ["GITHUB_EVENT_NAME"], payload, candidate)
        selected = select(base, changed)
    except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(2, f"Omega CI range: {error}\n")
    args.changed_paths.write_bytes(changed)
    print(f"Omega CI candidate {candidate}, base {base or 'initial'}, checks {selected}")
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        for name, enabled in selected.items():
            print(f"{name}={str(enabled).lower()}", file=output)


if __name__ == "__main__":
    main()

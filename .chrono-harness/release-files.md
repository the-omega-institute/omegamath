# OmegaMath release files

The OmegaMath release maintainer owns these files. The release maintainer dispatches the workflow after the independent dev push check. Downstream Lake projects use the resulting source pin and archive digests.

| File | Inputs and dependencies | Operation and consumer | Cost |
| --- | --- | --- | --- |
| `.github/workflows/release.yml` | Exact workflow and source SHA, successful full `check.yml` run and attempt from dev, pinned actions, native Linux arm64 and macOS arm64 runners | Dispatch the RC from dev, then the stable release from the RC tag. Stage archives for the publisher for seven days. | Native build duration and storage are unknown until the first run. |
| `.github/scripts/omegamath-release-build.sh` | Source libraries, Lake config and lock, Lean from `lean-toolchain`, Mathlib artifacts | Build, pack and verify the public libraries and native backend planner. The publish job consumes the resulting native archive. | Build duration and archive size are unknown. |
| `.github/scripts/omegamath-release.py` | GitHub Actions run and attempt, source commit, staged or published RC archives, standard GitHub Actions token | Verify independent CI, publish the release, and read back the tag and SHA-256 digests. Downstream projects consume the published manifest and archives. | One upload per asset for each new release, plus one RC asset download for stable. |
| `.github/scripts/test-omegamath-release.py` | Release gate and mocked Actions run, job and step records | CI checks which source events and full-check results admit a release. | Local Python unit tests. |
| `docs/release.md` | Lake configuration and the workflow’s release assets | Document release dispatch, downstream pinning and archive verification for maintainers and consumers. | No execution cost. |
| `.chrono-harness/release-files.md` | Release workflow, scripts and documentation | Register release operations and their consumers for the release maintainer. | No execution cost. |

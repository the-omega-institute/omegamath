# OmegaMath release files

**English** | [简体中文](release-files.zh-CN.md)

The OmegaMath release maintainer owns these files and dispatches the release after an independent full check on the dev source commit. Downstream Lake projects use the resulting source pin and archive digest.

See the [release guide](../docs/release.md) for installation and publication steps.

| File | Inputs and dependencies | Operation and consumer | Cost |
| --- | --- | --- | --- |
| `.github/workflows/check.yml` | Fixed GitHub candidate and base, Lean toolchain, root Lake package, `checks/mathlib` pins and comparison inputs | Produce the required PR check and the independently verified source check for the release maintainer. Run the offline public smoke and restore Mathlib only in the comparison workspace when selected. | Local freshness check with the cache already materialized took 29.7 seconds on macOS arm64. CI cache download and comparison times are unknown. |
| `tools/ci/src/delta.rs` | GitHub event payload, checkout SHA and pinned Git endpoints | Write changed paths and select applicable public, comparison and CI script checks for `check.yml`. A change to comparison sources or pins selects the full comparison. | One Git diff per candidate with a baseline. |
| `tools/ci/src/tests.rs` | Delta selector and mocked Git commands and results | Verify the checked-out identity, full and scoped selection, and changed comparison and public build inputs for `check.yml`. | Local Rust tests with mocked commands. |
| `.github/workflows/release.yml` | Dispatched workflow SHA and independently checked source SHA, successful full `check.yml` run and attempt from dev, pinned actions, native Linux arm64 builder | Dispatch the RC from dev, then the stable release from the RC tag. Stage the Linux archive for the publisher for seven days. | Hosted native build duration and storage are unknown. |
| `tools/ci/src/build.rs` | Public source, root Lake config and lock, installed Lean from `lean-toolchain`, Linux network namespace or macOS sandbox | Run `omega-ci build` from the checkout root with `--public` for the CI build and downstream import or with a new absolute output directory to pack and verify a native archive. Both modes run offline from clean workspaces and exit nonzero on failure. The publish job consumes the verified Linux arm64 archive. | The v0.2.0 Linux archive occupied 40,648,570 bytes. |
| `tools/ci/src/release.rs` | GitHub Actions run and attempt, source commit, staged or published Linux arm64 RC archive, standard GitHub Actions token | Verify independent CI, publish the release, and read back the tag and SHA-256 digests. Downstream projects consume the published manifest and Linux archive. | One upload per asset for each new release, plus one RC asset download for stable. |
| `tools/ci/src/tests.rs` | Release gate, mocked Actions run, job and step records, and mocked RC downloads | CI checks the full-check gate, the single Linux arm64 archive and byte-identical RC promotion. | Local Rust tests with mocked commands. |
| `docs/release.md` and `docs/release.zh-CN.md` | Lake configuration and the workflow’s release assets | Document release dispatch, downstream pinning and archive verification for maintainers and consumers. | No execution cost. |
| `.chrono-harness/release-files.md` and `.chrono-harness/release-files.zh-CN.md` | Release workflow, scripts and documentation | Register release operations and their consumers for the release maintainer. | No execution cost. |
| `src/OmegaBuild/Plan.lean` | Pinned Lean kernel, official compiled imports and backend markers | Produce ordered backend decisions and transitive axiom evidence for downstream workers. The public build and full comparison exercise this producer. | Depends on the requested import closure. |
| `tools/audit/src/check.rs` | Pinned strict and reference builds, the public planner and the Lean fixture below | Run the registered full Omega check and include the planner regression before the library comparisons. | Includes a small fixture compile and planner invocation. |
| `checks/mathlib/fixtures/backend-plan/PlannerFixture.lean` | Root package marker command and pinned Lean | Supply compiled constructor cycles and hidden axiom dependencies to the full check. | One Lean module. |
| `checks/mathlib/fixtures/backend-plan/Check.lean` | The fixture artifacts, the planner and Lean's public `collectAxioms` | Check the ordered planner output against Lean, including cyclic constructor dependencies and private theorem and opaque dependencies. | One Lean invocation. |

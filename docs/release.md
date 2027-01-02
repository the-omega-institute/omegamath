# OmegaMath releases

**English** | [简体中文](release.zh-CN.md)

Pin the OmegaMath source by its full Git commit and the Lake archive by its SHA-256 digest. Both are recorded in `omegamath-release.json` on the release. Use the toolchain recorded in the same manifest. The root Lake manifest has no external packages.

Starting with v0.2.1, each release contains one Lake archive, `omegamath-aarch64-unknown-linux-gnu.tar.gz`. Linux arm64 CI builds it offline with the pinned Lean toolchain. It contains the compiled Lean modules, generated C and the native Linux `omegaBackendPlan` executable. Linux arm64 and macOS arm64 consumers use the same archive. Mathlib is used for the independent comparison in `checks/mathlib`. [OmegaMath releases](https://github.com/the-omega-institute/omegamath/releases)

The release workflow also publishes `omegamath-ci-linux-x86_64.zip` for OmegaMath CI. When the Actions cache is unavailable, CI can reuse a compatible ZIP from an earlier release. The manifest records its compatibility key as `ci_cache_key` and stores both file digests under `assets`, indexed by filename. Downstream Lake users need only the arm64 archive and its digest.

## CI build recovery

On pull requests, Omega checks the change from the first parent of the tested merge commit. Pushes to `dev`, `main` and other protected branches compare the event's before and after commits. A newly created protected work branch uses its unique common ancestor with the fetched `dev` history when available. Ordinary unprotected work branches receive their automatic Omega check when a pull request is opened. Changes to an individual comparison module or the product witness go through the audit planner. Cache and CI driver changes check the resolver and installation paths they affect. A release candidate still needs an independent full check. Use a manual run on `dev` to produce one.

The Omega check and the offline build of the public package run as two parallel jobs, `Omega check (EVENT)` and `Public package (EVENT)`. Each selects its work from the same commits, and neither reads output of the other. On pull requests the required name `check` passes only if both jobs succeeded. A release needs a run in which both succeeded.

For ordinary runs, `check.yml` restores the pinned Rust and Lean toolchains, Cargo crate downloads and the compiled Mathlib dependencies separately. The keys include the runner platform and the corresponding toolchain version or lock files. Only this repository's `dev` pushes and manual runs on `dev` populate these toolchain and dependency caches. Before selecting checks, the job restores the verified Cargo driver target using [its registered cache inputs](../.chrono-harness/ci/ordinary-cargo-cache.json). Cargo still runs its locked build and checks source freshness. Only a successful driver build on a protected `dev` push can save that target. A tagged recovery skips all Actions cache reads and writes.

The registered file checks use the Rust version from the existing mise recipe. The host bootstrap retains official Rustup download archives, and Rustup verifies the components when installing them. The [file-check cache configuration](../.chrono-harness/ci/build-cache.json) restores Cargo downloads and the Lean installation by exact key, and restores compatible Rust targets with source freshness checks. Only produced and verified outputs on a protected `dev` push can be saved. The selected checks and their original results remain determined by FILEMAP and the canonical harness.

After resolving the pinned packages in `checks/mathlib`, the driver uses [lean-build-cache](https://github.com/the-omega-institute/lean-build-cache) to ask Lake whether `Mathlib` is current. A hit skips the download. A miss runs `lake exe cache get`. In both cases the driver requires `lake --no-cache --no-build build @mathlib/+Mathlib:olean` to succeed before the comparison. A failed or timed-out probe stops the job.

When the CI archive is unavailable, the root compiler reader checks the promoted `lean-modules-<source>` index with the shared tools. It selects modules using the current compiler keys and affected targets, restores compatible shards through Actions cache or the verified Release, and asks Lake to check the restored modules without building. A miss allows the required compilation to proceed.

Ordinary Omega checks can also reuse exact comparison, Portable Common, InitPort, and native root executable products via lean-build-cache. These caches use independent identities for their actual Lake configuration, selected targets and effective compiler or generator inputs. The package version in `lakefile.toml` is not a compiler input, so the module shards, the CI build archive, the native executables and InitPort keep their keys when only the version changes. The reader checks the successful protected dev push, workflow attempt, upload and artifact digest before presenting an exact receipt to the shared tool. Lake checks the selected artifacts with building disabled or the real InitPort consumer verifies the generated library in private. Cache misses and rejected bundles run the normal build. The protected writer can upload new products after the ordinary check and pinned-input verification succeed.

Linux x64 CI also retains a bounded local Lake artifact cache for Portable Hosted queries inside the existing CI archive. Its key includes the current projected input files, including private compiler parts. The normal trace checks and independent audit still run after a hit.

When the registered file check selects the library test, the input preparation builds the compiler reader at the source revision used by the cache publisher. The reader checks public Release shards without GitHub credentials and Lake verifies restored modules before the existing `lake build` and `lake test` commands. Keep the [reader revision](../.chrono-harness/ci/github.json) aligned with the [publisher revision](../.github/actions/compiler-tools/action.yml) when changing the compiler cache version.

The protected `dev` cache publication workflow uses the same compiler planner, checkpoint workers and coordinator as gln. The workflow records its pinned source and attempt in the `cache-release` deployment environment, stages the candidate index, verifies exact recovery in a separate job and promotes the verified index. The deployment status records the publication result. The toolchain and the compiler publisher's locked Cargo build use platform-specific caches. The product release workflow below retains its independent full-check and offline product requirements.

`check.yml` builds the driver from the checkout and selects the checks first. Jobs that need Lean try the same commit, the same full compatibility key, and then the Lake compilation key. The driver checks the successful run on this repository's `dev`, its attempt and the SHA-256 in the artifact name. That run has either passed the full check and staged the ZIP as `omega-ci-build-ATTEMPT-SHA256`, or passed the affected checks with both libraries compiled completely and recorded the digest as `omega-ci-affected-ATTEMPT-SHA256`. Releases accept only the first. For an archive with a different full key, it recomputes both keys from the fixed source and candidate Git trees. Changes to the CI or InitPort Rust drivers and audit probes can reuse the Lake directories when the remaining compilation inputs agree. Only those two directories are extracted and the freshly compiled Cargo driver is used. On a miss or failed validation it reads published manifests, including RCs, newest first. It checks the exact compatible release's tag commit, asset digests and producer identity in the ZIP. Look for `CI build restored from Actions`, `CI build restored from Release` or `Cold CI build` in the log. Missing or invalid inputs allow a cold build.

The key covers platform, toolchains, build settings, dependency locks, C sources and Rust sources. Lean modules and Markdown guides are not part of it, so added modules keep the archive usable. Lake compares the modules it is asked for and their imports by content and compiles new, edited and dependent ones. Before extracting, the driver lists the modules deleted or renamed since the producing commit and leaves out all their outputs. Without that commit in the local history it restores nothing. The ZIP covers `.lake/build`, `checks/mathlib/.lake/build` and the shared `tools/ci/target`. It excludes `omega-checks` reports, third-party package directories and temporary projections. Each ZIP must be under 2 GiB and expand to at most 8 GiB and 250,000 files. Failed extraction discards the staging directory. A disk error installing the validated directories stops the job before a partial build can be used. The offline package build still starts clean. Current audits and Verus checks run independently.

## Downstream installation

In an empty directory, put the release manifest’s `toolchain` value in `lean-toolchain` and save the following as `lakefile.toml`. Replace the placeholder with the full `source` commit. For an existing project, add just the `[[require]]` block and use the same toolchain.

~~~toml
name = "consumer"

[[require]]
name = "omegamath"
git = "https://github.com/the-omega-institute/omegamath"
rev = "FULL_OMEGAMATH_SOURCE_SHA"
~~~

Run `lake update` on first use and whenever you change the pin. Commit the resulting `lake-manifest.json`. Save the [home page proof](../README.md#build-and-import) as `Consumer.lean`, including `prelude` and the single import. Append these lines to check both sides at `a = 2` and `k = 3`. Each should print `36`.

~~~lean
#reduce ((2 : Omega.Nat).mul 3).mul ((2 : Omega.Nat).mul 3)
#reduce ((2 : Omega.Nat).mul 2).mul ((3 : Omega.Nat).mul 3)
~~~

### Build from source

The minimal project has no default target. Build the imported module explicitly, then check the consumer in its own Lean process.

~~~sh
lake --no-cache build +OmegaMath.Data.Nat
lake env lean Consumer.lean
~~~

For a file that imports `OmegaMath`, build `+OmegaMath`. For an official-only topic such as `OmegaMath.Data.BitWord`, build and import that module separately.

### Install the archive

To reuse the release archive, skip the source build above. Start with a fresh package build directory and verify the archive for the selected tag against your pinned SHA-256.

~~~bash
set -euo pipefail

# Set these from the downstream dependency and asset pins.
: "${OMEGAMATH_TAG:?}" "${OMEGAMATH_SOURCE:?}" "${OMEGAMATH_ARCHIVE_SHA256:?}"

lake env true
pkg=.lake/packages/omegamath
repo=https://github.com/the-omega-institute/omegamath
archive=omegamath-aarch64-unknown-linux-gnu.tar.gz
test "$(git -C "$pkg" rev-parse HEAD)" = "$OMEGAMATH_SOURCE"

download=$(mktemp -d)
trap 'rm -rf -- "$download"' EXIT
curl --fail --silent --show-error --location \
  "$repo/releases/download/$OMEGAMATH_TAG/$archive" --output "$download/$archive"
printf '%s  %s\n' "$OMEGAMATH_ARCHIVE_SHA256" "$download/$archive" | shasum -a 256 -c -

build="$pkg/.lake/build"
test ! -e "$build"
mkdir -p "$build"
platform="$(uname -s)-$(uname -m)"
case "$platform" in
  Linux-aarch64) tar -xzf "$download/$archive" -C "$build" ;;
  Darwin-arm64) tar -xzf "$download/$archive" -C "$build" --exclude '*.c.o*' ./lib/lean ./ir ;;
  *) echo "Expected Linux arm64 or macOS arm64" >&2; exit 1 ;;
esac

lake --no-cache --no-build build \
  @omegamath/OmegaInit @omegamath/OmegaMathlib @omegamath/OmegaMath @omegamath/OmegaBuild
if [ "$platform" = Linux-aarch64 ]; then
  lake --no-cache --no-build build @omegamath/omegaBackendPlan
else
  lake --no-cache build @omegamath/omegaBackendPlan
fi
lake env lean Consumer.lean
"$build/bin/omegaBackendPlan" "$(lake env printenv LEAN_PATH)" OmegaMath.Data.Nat
~~~

Use the 64 hexadecimal digest characters after `sha256:` in the manifest. On Linux arm64, Lake reuses the packed executable. On macOS arm64, it compiles the planner’s native objects from the packed C and links a local executable. After the two `36` results, the planner should print `{"declarations":[],"mathlibOnly":{}}`. This reports no official-only restriction for the requested module. The strict kernel replay is a [separate check](../src/README.md).

## Publication

Use the base version from `lakefile.toml`. Incompatible upgrades change the major version, for example from 1.x.x to 2.x.x. Compatible upgrades keep the major version and advance the minor version. From `dev`, publish candidates as `vVERSION-rc.N` and test builds as `vVERSION-test.N`, where `N` is a positive integer. Use a fresh number for each build. Only a verified RC can be promoted to `vVERSION` from `main`.

To check recovery, dispatch `check.yml` on the same source with `restore_release` set to the published tag. This skips Actions cache restoration, requires the selected release to restore successfully and runs the full check without producing another cache. Leave this input empty for ordinary CI. Consumers that pin the whole JSON receipt must copy the full new manifest, including its CI fields, when updating.

Dispatch `release.yml` once both `Run full Omega check` and `Stage Omega CI build for release` succeed in the same `check.yml` job on the exact landed `dev` commit. A successful `dev` push run can supply this result. If the push ran scoped checks or the staged ZIP expired, dispatch `check.yml` on `dev` for the same source and wait for completion. Supply the full source SHA and the successful run and attempt numbers. The gate requires one unexpired artifact named `omega-ci-build-ATTEMPT-SHA256`, where the digest covers the ZIP inside the Actions artifact. A missing or ambiguous artifact stops the RC before the native build.

The gate runs from the dispatched workflow revision. An RC uses the version and toolchain from the supplied source even when dev advances after its full check. The workflow checks out that source and builds the Lake archive on `ubuntu-24.04-arm`. This runner builds in a clean workspace with networking disabled and checks that the root manifest has no packages. It unpacks the archive into a fresh downstream workspace, imports every compiled module, and runs the unpacked planner.

The release jobs reuse platform-specific pinned Rust and Cargo downloads. The ARM64 build also restores the pinned elan and Lean installation, then verifies the versions using the same installer as CI. The product build and downstream import still run in their clean workspaces.

The publisher downloads the selected ZIP from the checked run with `actions: read`. Before creating a draft, it verifies the ZIP's SHA-256, source, run and attempt without running the cached binaries. Both the ZIP and the Lake archive are staged in Actions for seven days from their respective uploads.

~~~bash
gh workflow run release.yml --repo the-omega-institute/omegamath --ref dev \
  -f tag=v0.2.1-rc.1 -f source="$SOURCE" \
  -f ci_run="$CI_RUN" -f ci_attempt="$CI_ATTEMPT"
~~~

Use the Actions completion notification for the run result. Validate the published RC in the downstream Linux arm64 CI and on macOS arm64 using the same source and asset digest. Once `main` points at the accepted RC commit, promote it from `main` with the same source and CI attempt.

~~~bash
RC=v0.2.1-rc.1
gh workflow run release.yml --repo the-omega-institute/omegamath --ref main \
  -f tag=v0.2.1 -f candidate="$RC" -f source="$SOURCE" \
  -f ci_run="$CI_RUN" -f ci_attempt="$CI_ATTEMPT"
~~~

The stable job verifies the original check and downloads all three files from the RC, so the staged Actions artifacts may already have expired. It verifies and publishes the same bytes. Both publication paths upload to a draft, verify GitHub’s asset digests and read back the published tag commit and assets. A retry can resume a matching draft. Existing published tags and assets are verified against the intended release bytes.

[OmegaMath home](../README.md) · [Release files and responsibilities](../.chrono-harness/release-files.md)

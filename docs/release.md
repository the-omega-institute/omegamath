# OmegaMath releases

Pin the OmegaMath source by its full Git commit and the Lake archive by its SHA-256 digest. Both are recorded in `omegamath-release.json` on the release. The first release uses the official `leanprover/lean4:v4.35.0` toolchain. The root Lake manifest has no external packages.

| Consumer | Lake archive |
| --- | --- |
| GitHub Actions `ubuntu-24.04-arm` | `omegamath-aarch64-unknown-linux-gnu.tar.gz` |
| macOS arm64 | `omegamath-arm64-apple-darwin24.6.0.tar.gz` |

Each archive is an unmodified `lake pack` output with `OmegaInit`, `OmegaMathlib`, `OmegaMath`, `OmegaBuild.Commands` and the native `omegaBackendPlan` executable. The build and archive smoke test run offline with the pinned Lean toolchain. Mathlib is used for the independent comparison in `checks/mathlib`. [OmegaMath releases](https://github.com/the-omega-institute/omegamath/releases)

## Downstream installation

Set the Git revision in the downstream Lake configuration to the release manifest’s `source` field. Use the same Lean toolchain. Run `lake update` when changing the pin and commit the downstream lock file.

~~~toml
[[require]]
name = "omegamath"
git = "https://github.com/the-omega-institute/omegamath"
rev = "FULL_OMEGAMATH_SOURCE_SHA"
~~~

`preferReleaseBuild = true` lets Lake try the public archive URL when it finds a release tag at the pinned commit. Lake chooses one exact-match tag when several release tags point to the same commit. Stable carries the same bytes as the RC selected for promotion. For a digest-pinned installation, download the archive for the selected tag and verify its SHA-256 before extracting it.

~~~bash
set -euo pipefail

# Set these from the downstream dependency and asset pins.
: "${OMEGAMATH_TAG:?}" "${OMEGAMATH_SOURCE:?}" "${OMEGAMATH_ARCHIVE_SHA256:?}"

lake env true
pkg=.lake/packages/omegamath
repo=https://github.com/the-omega-institute/omegamath
archive=$(printf '%s\n' 'import Lake' '#eval IO.println (Lake.defaultBuildArchive `omegamath)' \
  | lean --stdin)
test "$(git -C "$pkg" rev-parse HEAD)" = "$OMEGAMATH_SOURCE"

download=$(mktemp -d)
trap 'rm -rf -- "$download"' EXIT
curl --fail --silent --show-error --location \
  "$repo/releases/download/$OMEGAMATH_TAG/$archive" --output "$download/$archive"
printf '%s  %s\n' "$OMEGAMATH_ARCHIVE_SHA256" "$download/$archive" | shasum -a 256 -c -

test ! -e "$pkg/.lake/build"
mkdir -p "$pkg/.lake/build"
tar -xzf "$download/$archive" -C "$pkg/.lake/build"
~~~

Use the 64 hexadecimal digest characters after `sha256:` in the release manifest. The archive expands into the package’s standard Lake build directory. A public downstream workflow can use the same commands without a GitHub credential.

Confirm that Lake can use the installed OmegaMath build.

~~~bash
lake --no-cache --no-build build \
  @omegamath/OmegaInit @omegamath/OmegaMathlib @omegamath/OmegaMath \
  @omegamath/OmegaBuild @omegamath/omegaBackendPlan
~~~

## Publication

Use the base version from `lakefile.toml`. The preview tag is `vVERSION-rc.N`, where `N` is a positive integer, and the stable tag is `vVERSION`. Start with `v0.1.0-rc.1` and use a new RC number when another candidate is needed.

Dispatch `release.yml` after the `Run full Omega check` step succeeds in `check.yml` on the exact landed `dev` commit. A successful `dev` push run can supply this result. If the push ran scoped checks, dispatch `check.yml` on `dev` for the same commit and wait for completion. Supply the full source SHA and the successful full check run and attempt numbers. The release workflow verifies the source, run and attempt, then builds both archives on native runners. Each runner builds in a clean workspace with networking disabled and checks that the root manifest has no packages. It unpacks the archive into a fresh downstream workspace, imports every compiled module, and runs the unpacked planner.

~~~bash
gh workflow run release.yml --repo the-omega-institute/omegamath --ref dev \
  -f tag=v0.1.0-rc.1 -f source="$SOURCE" \
  -f ci_run="$CI_RUN" -f ci_attempt="$CI_ATTEMPT"
~~~

Use the Actions completion notification for the run result. Validate `v0.1.0-rc.1` in the downstream Linux arm64 runner and on macOS arm64 using the pinned source and archive digests. After both platforms pass, promote the accepted RC from its tag with the same source and CI attempt. For the first release, set `RC` to the actual accepted tag and use the following command.

~~~bash
RC=v0.1.0-rc.1
gh workflow run release.yml --repo the-omega-institute/omegamath --ref "$RC" \
  -f tag=v0.1.0 -f candidate="$RC" -f source="$SOURCE" \
  -f ci_run="$CI_RUN" -f ci_attempt="$CI_ATTEMPT"
~~~

The stable job downloads and verifies the RC assets, including the manifest, and publishes the same bytes. Both publication paths upload to a draft, verify GitHub’s asset digests and read back the published tag commit and assets. A retry can resume a matching draft. For an RC publish-job retry, the original Actions artifacts are available for seven days. Existing published tags and assets are verified against the intended release bytes.

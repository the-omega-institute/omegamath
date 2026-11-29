# OmegaMath releases

Pin the OmegaMath source by its full Git commit and the Lake archive by its SHA-256 digest. Both are recorded in `omegamath-release.json` on the release. Use the toolchain recorded in the same manifest. The root Lake manifest has no external packages.

Starting with v0.2.1, each release contains one Lake archive, `omegamath-aarch64-unknown-linux-gnu.tar.gz`. Linux arm64 CI builds it offline with the pinned Lean toolchain. It contains the compiled public modules, generated C and the native Linux `omegaBackendPlan` executable. The strict backend is included under `strict/` in archives built with the strict release workflow. Linux arm64 and macOS arm64 consumers use the same archive. Mathlib is used for the independent comparison in `checks/mathlib`. [OmegaMath releases](https://github.com/the-omega-institute/omegamath/releases)

## Downstream installation

Set the Git revision in the downstream Lake configuration to the release manifest’s `source` field. Use the same Lean toolchain. Run `lake update` when changing the pin and commit the downstream lock file.

~~~toml
[[require]]
name = "omegamath"
git = "https://github.com/the-omega-institute/omegamath"
rev = "FULL_OMEGAMATH_SOURCE_SHA"
~~~

Lake uses the source checkout by default. To use the published build, install the archive for the selected tag into a fresh package build directory and verify its SHA-256 against the downstream pin.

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
case "$(uname -s)-$(uname -m)" in
  Linux-aarch64) tar -xzf "$download/$archive" -C "$build" ;;
  Darwin-arm64) tar -xzf "$download/$archive" -C "$build" --exclude '*.c.o*' --exclude './bin' --exclude './strict/native' ;;
  *) echo "Expected Linux arm64 or macOS arm64" >&2; exit 1 ;;
esac

lake --no-cache --no-build build \
  @omegamath/OmegaInit @omegamath/OmegaMathlib @omegamath/OmegaMath @omegamath/OmegaBuild
lake --no-cache build @omegamath/omegaBackendPlan
~~~

Use the 64 hexadecimal digest characters after `sha256:` in the manifest. On Linux arm64, Lake reuses the packed executable. On macOS arm64, it compiles the planner’s native objects from the packed C and links a local executable. Both platforms can import the packed Lean modules.

## Using the strict backend

Archives with a `strict/` directory supply the generated `OmegaInit` modules, the ported `OmegaMathlib` modules and the `OmegaMath` modules that support the strict backend. The installation above extracts their portable Lean artifacts and coverage inventory on both supported platforms.

A strict client starts with `prelude` and can import a single module directly. From the downstream project, use the pinned Lean executable with the unpacked strict library as its search path.

~~~lean
module
prelude
import OmegaMathlib.Data.Nat.Fib.Basic

example (n : Omega.Nat) : Omega.Eq (Omega.Nat.fib n) (Omega.Nat.fib n) := Omega.rfl
~~~

~~~bash
LEAN_PATH="$PWD/$build/strict/lib" lean Example.lean
~~~

The `strict/native` directory supplies Linux arm64 link objects. The inventory records the checked public interfaces and the remaining gaps by module and declaration.

## Publication

Use the base version from `lakefile.toml`. The preview tag is `vVERSION-rc.N`, where `N` is a positive integer, and the stable tag is `vVERSION`. Use a new RC number for each candidate.

Dispatch `release.yml` after the `Run full Omega check` step succeeds in `check.yml` on the exact landed `dev` commit. A successful `dev` push run can supply this result. If the push ran scoped checks, dispatch `check.yml` on `dev` for the same commit and wait for completion. Supply the full source SHA and the successful full check run and attempt numbers. The gate runs from the dispatched workflow revision. An RC uses the version and toolchain from the supplied source even when dev advances after its full check. The workflow verifies the source, run and attempt, then checks out that source and builds the archive on `ubuntu-24.04-arm`. The runner prepares the pinned Mathlib comparison dependencies before the offline build. It checks that the public root manifest has no packages, unpacks the archive into a fresh downstream workspace, imports each backend independently and runs the unpacked planner. The verifier replays the unpacked strict declarations and checks their public axiom dependencies.

~~~bash
gh workflow run release.yml --repo the-omega-institute/omegamath --ref dev \
  -f tag=v0.2.1-rc.1 -f source="$SOURCE" \
  -f ci_run="$CI_RUN" -f ci_attempt="$CI_ATTEMPT"
~~~

Use the Actions completion notification for the run result. Validate the published RC in the downstream Linux arm64 CI and on macOS arm64 using the same source and asset digest. Promote the accepted RC from its tag with the same source and CI attempt.

~~~bash
RC=v0.2.1-rc.1
gh workflow run release.yml --repo the-omega-institute/omegamath --ref "$RC" \
  -f tag=v0.2.1 -f candidate="$RC" -f source="$SOURCE" \
  -f ci_run="$CI_RUN" -f ci_attempt="$CI_ATTEMPT"
~~~

The stable job downloads and verifies the RC assets, including the manifest, and publishes the same bytes. Both publication paths upload to a draft, verify GitHub’s asset digests and read back the published tag commit and assets. A retry can resume a matching draft. For an RC publish-job retry, the original Actions artifacts are available for seven days. Existing published tags and assets are verified against the intended release bytes.

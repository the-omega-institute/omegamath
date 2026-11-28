#!/usr/bin/env bash
set -euo pipefail

output=${1:?Usage: bash .github/scripts/omegamath-release-build.sh /absolute/output/directory}
if [[ "$output" != /* || -e "$output" || -e .lake/build ]]; then
  echo 'Use a new absolute output directory and a checkout with no root .lake/build.' >&2
  exit 2
fi

export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN=$(<lean-toolchain)
archive_name=$(printf '%s\n' 'import Lake' '#eval IO.println (Lake.defaultBuildArchive `omegamath)' \
  | lean --stdin)

lake exe cache get
lake --no-cache build OmegaInit OmegaMathlib OmegaMath OmegaBuild omegaBackendPlan
lake pack
test -s ".lake/$archive_name"

# Consume a fresh copy of the pinned source as a dependency. Only the public
# dependencies are shared with the producer.
consumer=$(mktemp -d)
trap 'rm -rf -- "$consumer"' EXIT
mkdir -p "$consumer/omegamath/.lake" "$consumer/.lake"
cp -R lakefile.toml lake-manifest.json lean-toolchain src strict "$consumer/omegamath/"
ln -s "$PWD/.lake/packages" "$consumer/omegamath/.lake/packages"
ln -s "$PWD/.lake/packages" "$consumer/.lake/packages"
cp lean-toolchain "$consumer/lean-toolchain"
cat > "$consumer/lakefile.toml" <<'TOML'
name = "releaseSmoke"

[[require]]
name = "omegamath"
path = "omegamath"
TOML
cat > "$consumer/Smoke.lean" <<'LEAN'
import OmegaInit
import OmegaMathlib
import OmegaMath
import OmegaBuild.Commands

compile_only_with_mathlib
LEAN

lake -d "$consumer/omegamath" unpack "$PWD/.lake/$archive_name"
MATHLIB_NO_CACHE_ON_UPDATE=1 lake -d "$consumer" update
lake -d "$consumer" --no-cache --no-build build \
  @omegamath/OmegaInit @omegamath/OmegaMathlib @omegamath/OmegaMath \
  @omegamath/OmegaBuild @omegamath/omegaBackendPlan
lake -d "$consumer" env lean "$consumer/Smoke.lean"
search_path=$(lake -d "$consumer" env printenv LEAN_PATH)
"$consumer/omegamath/.lake/build/bin/omegaBackendPlan" "$search_path" OmegaBuild.Commands

mkdir -p "$output"
cp ".lake/$archive_name" "$output/"

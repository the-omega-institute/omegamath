#!/usr/bin/env bash
set -euo pipefail

public_smoke() {
  local output=$1
  local work producer consumer package archive_name='' search_path
  local strict_product strict_lib
  local targets=(OmegaInit OmegaMathlib OmegaMath OmegaBuild omegaBackendPlan)
  local downstream_targets=()

  export ELAN_TOOLCHAIN LAKE_CACHE_DIR=''
  ELAN_TOOLCHAIN=$(<lean-toolchain)
  unset LEAN_PATH LEAN_SRC_PATH
  work=$(mktemp -d "${2%/}/omega-public.XXXXXXXX")
  trap "$(printf 'rm -rf -- %q' "$work")" EXIT
  consumer="$work/consumer"
  package="$consumer/omegamath"
  producer="$package"
  if [[ "$output" != --public ]]; then
    producer="$work/producer"
  fi
  mkdir -p "$producer" "$consumer"
  cp -R lakefile.toml lake-manifest.json lean-toolchain src "$producer/"
  cp lean-toolchain "$consumer/lean-toolchain"

  (
    cd "$producer"
    assert_packages lake-manifest.json
    lake --no-cache update
    assert_packages lake-manifest.json
    lake --no-cache build
    lake --no-cache build omegaBackendPlan

    # Import every compiled public module from the downstream workspace.
    cd .lake/build/lib/lean
    find . -type f -name '*.olean' -print |
      LC_ALL=C sort |
      sed -e 's|^\./||' -e 's|\.olean$||' -e 's|/|.|g' -e 's|^|import |' > "$consumer/Smoke.lean"
  )
  test -s "$consumer/Smoke.lean"
  cat >> "$consumer/Smoke.lean" <<'LEAN'

example : Omega.Nat = Nat := rfl
LEAN

  if [[ "$output" != --public ]]; then
    strict_product="$work/strict-product"
    build_strict "$strict_product"
    install_strict "$strict_product" "$producer/.lake/build/strict"
    archive_name=$(printf '%s\n' 'import Lake' '#eval IO.println (Lake.defaultBuildArchive `omegamath)' |
      lean --stdin)
    lake -d "$producer" --no-cache pack
    test -s "$producer/.lake/$archive_name"
    mkdir "$package"
    cp -R "$producer"/{lakefile.toml,lake-manifest.json,lean-toolchain,src} "$package/"
    lake -d "$package" --no-cache unpack "$producer/.lake/$archive_name"
  fi

  cat > "$consumer/lakefile.toml" <<'TOML'
name = "releaseSmoke"

[[require]]
name = "omegamath"
path = "omegamath"
TOML
  lake -d "$consumer" --no-cache update
  assert_packages "$consumer/lake-manifest.json" omegamath
  for target in "${targets[@]}"; do
    downstream_targets+=("@omegamath/$target")
  done
  lake -d "$consumer" --no-cache --no-build build "${downstream_targets[@]}"
  lake -d "$consumer" --no-cache env lean "$consumer/Smoke.lean"
  search_path=$(lake -d "$consumer" --no-cache env printenv LEAN_PATH)
  "$package/.lake/build/bin/omegaBackendPlan" "$search_path" OmegaBuild.Commands

  if [[ "$output" != --public ]]; then
    strict_lib="$package/.lake/build/strict/lib"
    diff -qr "$producer/.lake/build/strict" "$package/.lake/build/strict"
    verify_strict "$strict_lib" "$consumer"
    mkdir -p "$output"
    cp "$producer/.lake/$archive_name" "$output/"
  fi
}

build_strict() {
  python3 src/OmegaChecks/strict_lake.py build OmegaInit
  python3 src/OmegaChecks/InitPort/build.py --isolated-only "$1"
}

install_strict() {
  local product=$1 destination=$2
  mkdir -p "$destination"
  mv "$product/lib" "$product/native" "$product/init-inventory.json" "$product/init-gaps.tsv" "$destination/"
}

verify_strict() {
  local library=$1 consumer=$2
  local modules=()
  local name
  for name in OmegaInit OmegaMathlib OmegaMath; do
    test -s "$library/$name.olean.private"
  done
  while IFS= read -r name; do
    modules+=("$name")
  done < <(cd "$library" && find . -type f -name '*.olean' -print |
    LC_ALL=C sort | sed -e 's|^\./||' -e 's|\.olean$||' -e 's|/|.|g')
  {
    printf 'module\nprelude\n'
    printf 'import %s\n' "${modules[@]}"
    cat <<'LEAN'
#check Omega.Nat.fib
example (n : Omega.Nat) : Omega.Eq n n := Omega.rfl
LEAN
  } > "$consumer/StrictSmoke.lean"
  (cd "$consumer" && LEAN_PATH="$library" lean StrictSmoke.lean)
  lake env lean --run src/OmegaChecks/InitPort/ExportAxioms.lean --check "$library" "${modules[@]}"
}

assert_packages() {
  python3 - "$@" <<'PY'
import json
from pathlib import Path
import sys

path = Path(sys.argv[1])
packages = json.loads(path.read_text())["packages"]
if not isinstance(packages, list):
    raise SystemExit(f"{path}: packages must be an array")
actual = [(package["name"], package["type"]) for package in packages]
expected = [(name, "path") for name in sys.argv[2:]]
if actual != expected:
    raise SystemExit(f"{path}: expected packages {expected}, got {actual}")
PY
}

if [[ "${BASH_SOURCE[0]}" == "$0" ]]; then
  output=${1:?Usage: bash .github/scripts/omegamath-release-build.sh --public or /absolute/output/directory}
  if [[ $# != 1 || ( "$output" != --public && ( "$output" != /* || -e "$output" || -L "$output" ) ) ]]; then
    echo 'Pass --public or a new absolute output directory.' >&2
    exit 2
  fi

  smoke=(bash -c 'source "$1"; public_smoke "$2" "$3"' bash "$0" "$output" "${RUNNER_TEMP:-${TMPDIR:-/tmp}}")
  case "$(uname -s)" in
    Darwin)
      exec sandbox-exec -p '(version 1)(allow default)(deny network*)' "${smoke[@]}"
      ;;
    Linux)
      # Reuse the hosted runner's existing sudo access to create the network
      # namespace, then drop back to the runner user before executing Lake.
      exec sudo -n unshare --net -- runuser -u "$(id -un)" -- env \
        "PATH=$PATH" "TMPDIR=${TMPDIR:-/tmp}" "ELAN_HOME=${ELAN_HOME:-$HOME/.elan}" \
        "LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}" "${smoke[@]}"
      ;;
    *)
      echo 'The offline smoke build requires Linux or macOS.' >&2
      exit 2
      ;;
  esac
fi

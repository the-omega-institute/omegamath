#!/bin/sh
if [ "$#" -lt 2 ]; then
    printf '%s\n' 'Expected the registered base and candidate.' >&2
    exit 2
fi
base=$1
candidate=$2
shift 2

if scope=$(CARGO_TARGET_DIR="$PWD/tools/ci/target" cargo run --quiet --locked \
    --manifest-path tools/ci/Cargo.toml -- library-scope "$base" "$candidate"); then
    if [ "$scope" = package-version-only ]; then
        printf '%s\n' 'Only the package version changed; no affected strict library checks.'
        exit 0
    fi
else
    printf '%s\n' 'Cannot establish version-only scope; checking the registered library roots.' >&2
fi

probe_comparison() {
    module_count=$#
    for module do
        set -- "$@" "@mathlib/+${module}:olean"
    done
    shift "$module_count"
    lake --no-cache --no-build build "$@"
}

prepare_comparison() (
    cd checks/mathlib || exit "$?"
    unset LEAN_PATH LEAN_SRC_PATH

    status=0
    probe_comparison "$@" || status=$?
    case "$status" in
        0) exit 0 ;;
        3) lake exe cache get "$@" ;;
        *) exit "$status" ;;
    esac
)

if [ "${CHRONO_CHECK_SOURCE:-}" = ci ] && [ "$#" -gt 0 ]; then
    prepare_comparison "$@" || printf '%s\n' \
        'Mathlib comparison cache unavailable. Continuing with the ordinary Lake build.' >&2
fi
# The audit driver embeds its source checkout path at compile time.
# Keep its Cargo cache local to the checkout being verified.
export CARGO_TARGET_DIR="$PWD/tools/audit/target"
exec lake test -- OmegaInit OmegaMathlib OmegaMath

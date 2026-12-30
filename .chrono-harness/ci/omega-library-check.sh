#!/bin/sh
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
exec lake test -- OmegaInit OmegaMathlib OmegaMath

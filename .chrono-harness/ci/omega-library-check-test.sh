#!/bin/sh
set -eu
entry="$PWD/.chrono-harness/ci/omega-library-check.sh"
work=$(mktemp -d "${TMPDIR:-/tmp}/omega-comparison-test.XXXXXXXX")
trap 'rm -rf "$work"' 0
mkdir -p "$work/bin" "$work/checks/mathlib"
work=$(cd "$work" && pwd -P)

# The actual adapter sees only this Lake executable.
cat > "$work/bin/lake" <<'MOCK'
#!/bin/sh
printf '%s|%s|%s|%s|' "$(pwd -P)" "${LEAN_PATH-unset}" "${LEAN_SRC_PATH-unset}" "${CARGO_TARGET_DIR-unset}" >> "$calls"
printf '%s ' "$@" >> "$calls"
printf '\n' >> "$calls"
case "$1" in
    --no-cache) exit "$probe_exit" ;;
    exe) exit "$get_exit" ;;
    test) exit "$test_exit" ;;
    *) exit 99 ;;
esac
MOCK
chmod +x "$work/bin/lake"
cd "$work"
export PATH="$work/bin:$PATH" LEAN_PATH=outer-lean LEAN_SRC_PATH=outer-src CARGO_TARGET_DIR=outer-cargo
export calls="$work/calls" probe_exit=0 get_exit=0 test_exit=0

set -- Mathlib.Data.Nat.Choose.Basic Mathlib.Order.RelClasses \
    Mathlib.Data.Nat.Fib.Basic Mathlib.Data.Nat.Prime.Defs \
    Mathlib.Logic.Function.Basic Mathlib.Logic.Function.Defs
test_call="$work|outer-lean|outer-src|$work/tools/audit/target|test -- OmegaInit OmegaMathlib OmegaMath "
reference="$work/checks/mathlib|unset|unset|outer-cargo|"
probe_call="${reference}--no-cache --no-build build"
for module do probe_call="$probe_call @mathlib/+$module:olean"; done
probe_call="$probe_call "
get_call="${reference}exe cache get $* "

run_case() {
    expected_status=$1
    shift
    : > "$calls"
    status=0
    sh "$entry" "$@" > out 2> err || status=$?
    test "$status" -eq "$expected_status"
    cmp expected "$calls"
}

export CHRONO_CHECK_SOURCE=local
printf '%s\n' "$test_call" > expected
run_case 0 "$@"

export CHRONO_CHECK_SOURCE=ci
printf '%s\n' "$probe_call" "$test_call" > expected
run_case 0 "$@"
test ! -s err

export probe_exit=3
printf '%s\n' "$probe_call" "$get_call" "$test_call" > expected
run_case 0 "$@"
test ! -s err

export get_exit=5 test_exit=19
run_case 19 "$@"
test -s err

export probe_exit=1 test_exit=23
printf '%s\n' "$probe_call" "$test_call" > expected
run_case 23 "$@"
test -s err

export probe_exit=0 test_exit=42
run_case 42 "$@"
test ! -s err

printf '%s\n' "$test_call" > expected
run_case 42
printf '%s\n' 'Comparison cache adapter: seven cases passed.'

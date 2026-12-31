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
cat > "$work/bin/cargo" <<'MOCK'
#!/bin/sh
set -eu
test "$#" -eq 9
test "$CARGO_TARGET_DIR" = "$PWD/tools/ci/target"
test "$1" = run && test "$2" = --quiet && test "$3" = --locked
test "$4" = --manifest-path && test "$5" = tools/ci/Cargo.toml
test "$6" = -- && test "$7" = library-scope
test "$8" = "$base" && test "$9" = "$candidate"
printf '%s\n' invoked >> "$scope_calls"
printf '%s\n' "$scope_kind"
exit "$scope_exit"
MOCK
chmod +x "$work/bin/cargo"
cd "$work"
export PATH="$work/bin:$PATH" LEAN_PATH=outer-lean LEAN_SRC_PATH=outer-src CARGO_TARGET_DIR=outer-cargo
export calls="$work/calls" probe_exit=0 get_exit=0 test_exit=0
export base=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
export candidate=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
export scope_calls="$work/scope-calls" scope_kind=library scope_exit=0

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
    : > "$scope_calls"
    status=0
    sh "$entry" "$base" "$candidate" "$@" > out 2> err || status=$?
    test "$status" -eq "$expected_status"
    test "$(cat "$scope_calls")" = invoked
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

export scope_kind=package-version-only
: > expected
run_case 0 "$@"
grep -F 'Only the package version changed' out
test ! -s err

export scope_exit=17 scope_kind=package-version-only test_exit=0
printf '%s\n' "$probe_call" "$test_call" > expected
run_case 0 "$@"
test -s err

printf '%s\n' 'Comparison cache adapter: nine cases passed.'

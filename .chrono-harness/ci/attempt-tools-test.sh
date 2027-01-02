#!/bin/sh
set -eu
entry=${1:-"$PWD/.github/actions/compiler-tools/attempt-tools.sh"}
test -f "$entry"
work=$(mktemp -d "${TMPDIR:-/tmp}/omega-attempt-tools.XXXXXXXX")
trap 'rm -rf "$work"' 0
work=$(cd "$work" && pwd -P)
mkdir "$work/bin"

# Different identities catch accidental use of the worker run or workflow.
export GITHUB_REPOSITORY=the-omega-institute/omegamath GITHUB_REPOSITORY_ID=1475396720
export GITHUB_RUN_ID=52812401600 GITHUB_RUN_ATTEMPT=2
export GITHUB_WORKFLOW_SHA=7da0075c3d9d22c6c89aef7cd2b1ee5487a302c5
export parent=$GITHUB_RUN_ID retry=$GITHUB_RUN_ATTEMPT workflow=$GITHUB_WORKFLOW_SHA
export source=1111111111111111111111111111111111111111
tool=78ba0277bc57634677888f55fb248a328ddc3459
lock=0c17f670ef8a27b537bb0fd50a8743c2d21a39be65132732cb37d94315824c59
export pub=trureturing-compiler-publication coord=compiler-release-coordinator
export ph=73cfaf4cc0d9a59a0ad20fce5f20e87bcc18898957b7532d0c6a6f2e1533f183
export ch=133c50c1c506ab06e2c440fc3acdb9024730d4bf2aac7e2671782b0868673369
export calls="$work/calls" GITHUB_OUTPUT="$work/output"

# Only these sh doubles are on the production PATH. A bad invocation must not
# be mistaken for an expected cache miss, even inside a pipeline.
cat > "$work/mock" <<'MOCK'
#!/bin/sh
set -eu
cmd=${0##*/}
printf '%s\n' "$cmd" >> "$calls"
bad() { printf 'bad %s\n' "$cmd" >> "$calls"; exit 91; }
case "$cmd" in
    gh)
        test "$#" = 4 && test "$1" = api && test "$2" = --paginate && test "$3" = --slurp &&
            test "$4" = "repos/$GITHUB_REPOSITORY/actions/runs/$parent/artifacts?per_page=100" || bad
        printf '%s\n' "$scenario"
        ;;
    jq)
        test "$#" = 14 && test "$1" = -er || bad
        shift
        filter=${13}
        test -n "$filter" || bad
        test "$1 $2 $3" = "--arg run $parent" && test "$4 $5 $6" = "--arg repo $GITHUB_REPOSITORY_ID" || bad
        test "$7 $8 $9" = "--arg pin generation-pin-$parent" &&
            test "${10} ${11} ${12}" = "--arg plan compiler-resume-plan-$retry" || bad
        IFS= read -r input && test "$input" = "$scenario" || bad
        # The independent replay exercises jq itself. Here its exit and
        # two-line output are the parent selection API.
        case "$input" in
            unique) printf 'ids=18268268871,18269485150\nworkflow-sha=%s\n' "$workflow" ;;
            duplicate|missing|wrong-origin|no-digest) exit 5 ;;
            *) bad ;;
        esac
        ;;
    sha256sum)
        test "$#" = 2 && test "$*" = '-c -' && test "$PWD" = "$from" || bad
        IFS= read -r first && test "$first" = "$ph  $pub" || bad
        IFS= read -r second && test "$second" = "$ch  $coord" || bad
        if IFS= read -r extra; then bad; fi
        test "$scenario" != bad-digest || exit 1
        ;;
    cmp)
        test "$#" = 3 && test "$1" = -s && test "$2" = - && test "$3" = "$from/origin" || bad
        {
            while IFS= read -r line; do
                IFS= read -r expected <&3 && test "$line" = "$expected" || exit 1
            done
            if IFS= read -r extra <&3; then exit 1; fi
        } 3< "$3"
        ;;
    mkdir)
        case "$operation" in
            stage) test "$#" = 1 && test "$1" = "$dest" || bad ;;
            install) test "$#" = 2 && test "$1" = -p && test "$2" = "$dest" || bad ;;
            *) bad ;;
        esac
        ;;
    install)
        test "$#" = 5 && test "$1" = -m && test "$2" = 0555 &&
            test "$3" = "$from/$pub" && test "$4" = "$from/$coord" && test "$5" = "$dest/" || bad
        ;;
    *) bad ;;
esac
MOCK
chmod +x "$work/mock"
for cmd in gh jq sha256sum cmp mkdir install; do ln -s ../mock "$work/bin/$cmd"; done

cases=0
run_case() {
    cases=$((cases + 1))
    export scenario=$1 operation=$5
    status=$2 trace=$3 result=$4
    shift 4
    : > "$calls"
    : > "$GITHUB_OUTPUT"
    actual=0
    PATH="$work/bin" /bin/sh "$entry" "$@" > "$work/out" 2> "$work/err" || actual=$?
    seen=$(while IFS= read -r call; do printf '%s ' "$call"; done < "$calls")
    output=$(while IFS= read -r line; do printf '%s\n' "$line"; done < "$GITHUB_OUTPUT")
    if [ "$actual" != "$status" ] || [ "${seen% }" != "$trace" ] || [ "$output" != "$result" ]; then
        printf '%s/%s exit=%s calls=[%s] output=[%s]\n' "$operation" "$scenario" "$actual" "$seen" "$output" >&2
        cat "$work/err" >&2
        exit 1
    fi
}

export RUNNER_TEMP="$work/child"
export GITHUB_RUN_ID=52832152845 GITHUB_RUN_ATTEMPT=1 GITHUB_WORKFLOW_SHA=$source
selection="ids=18268268871,18269485150
workflow-sha=$workflow"
run_case unique 0 'gh jq' "$selection" select "$parent" "$retry"
for failure in duplicate missing wrong-origin no-digest; do
    run_case "$failure" 5 'gh jq' '' select "$parent" "$retry"
done

export RUNNER_TEMP="$work/parent"
export GITHUB_RUN_ID=$parent GITHUB_RUN_ATTEMPT=$retry GITHUB_WORKFLOW_SHA=$workflow
export from="$RUNNER_TEMP/omega-compiler-tools/release" dest="$RUNNER_TEMP/compiler-resume/tools"
mkdir -p "$from" "$dest"
: > "$from/$pub"
: > "$from/$coord"
run_case bad-source 0 '' '' stage "$source" "$source" "$lock"
run_case bad-lock 0 '' '' stage "$source" "$tool" "$lock-bad"
run_case bad-digest 0 sha256sum '' stage "$source" "$tool" "$lock"
test ! -e "$dest/origin"
test "$(cat "$work/out")" = "No pinned compiler tool pair to attach; workers will build from source."
run_case attach 0 'sha256sum mkdir install' '' stage "$source" "$tool" "$lock"
origin="run=$parent
attempt=$retry
source=$source
workflow=$workflow
tool-source=$tool
tool-lock-sha256=$lock
publisher-sha256=$ph
coordinator-sha256=$ch"
record="$dest/origin"
test "$(cat "$record")" = "$origin"

export GITHUB_RUN_ID=52832152845 GITHUB_RUN_ATTEMPT=1 GITHUB_WORKFLOW_SHA=$source
export RUNNER_TEMP="$work/child"
export from="$RUNNER_TEMP/compiler-parent/compiler-resume-plan-$retry/tools"
export dest="$RUNNER_TEMP/omega-compiler-tools/release"
set -- install "$parent" "$retry" "$source" "$workflow"
run_case no-attachment 0 '' '' "$@"
test "$(cat "$work/out")" = "No authenticated parent compiler tool pair; building from source."
mkdir -p "$from"
: > "$from/$pub"
run_case no-origin 0 '' '' "$@"
printf '%s\n' "$origin" > "$from/origin"
run_case missing-coordinator 0 cmp '' "$@"
: > "$from/$coord"
run_case wrong-run 0 cmp '' install 7 "$retry" "$source" "$workflow"
run_case no-such-attempt 0 '' '' install "$parent" 1 "$source" "$workflow"
# Keep the requested plan directory valid and vary one recorded field at a time.
for field in attempt tool-lock-sha256 publisher-sha256 coordinator-sha256; do
    while IFS= read -r row; do
        case "$row" in
            "$field="*) printf '%s=wrong\n' "$field" ;;
            *) printf '%s\n' "$row" ;;
        esac
    done < "$record" > "$from/origin"
    run_case "wrong-$field" 0 cmp '' "$@"
done
printf '%s\n' "$origin" > "$from/origin"
run_case wrong-source 0 cmp '' install "$parent" "$retry" "$workflow" "$workflow"
run_case wrong-workflow 0 cmp '' install "$parent" "$retry" "$source" "$source"
printf '%s\n' "$origin" "extra=unexpected" > "$from/origin"
run_case extra-origin 0 cmp '' "$@"
printf '%s\n' "$origin" > "$from/origin"
run_case bad-digest 0 'cmp sha256sum' '' "$@"
run_case reuse 0 'cmp sha256sum mkdir install' ready=true "$@"
export published_tool=be1a2bc1722b4238a96cf08efb52109a89e78349
export ph=1b9170748f3bc0a7bbdd10c3ab4c4aa943a1ae4cdc2c70b6727806727dcd4024
export ch=60360f382c1a49d908f6cbb101713048b1e9084bd1a5070d69bfa190ec3a8bec
profile=compiler-tools-v0.3.16
export RUNNER_TEMP="$work/parent-new"
export GITHUB_RUN_ID=$parent GITHUB_RUN_ATTEMPT=$retry GITHUB_WORKFLOW_SHA=$workflow
export from="$RUNNER_TEMP/omega-compiler-artifacts/release" dest="$RUNNER_TEMP/compiler-resume/tools"
mkdir -p "$from" "$dest"
: > "$from/$pub"
: > "$from/$coord"
run_case bad-source 1 '' '' stage "$source" "$tool" "$lock" "$from/$pub"
run_case bad-lock 1 '' '' stage "$source" "$published_tool" "$lock-bad" "$from/$pub"
run_case bad-digest 1 sha256sum '' stage "$source" "$published_tool" "$lock" "$from/$pub"
test ! -e "$dest/origin"
test ! -e "$dest/profile"
run_case attach-current 0 'sha256sum mkdir install' '' stage "$source" "$published_tool" "$lock" "$from/$pub"
record="$dest/origin"
test "$(cat "$dest/profile")" = "$profile"
test "$(cat "$record")" = "run=$parent
attempt=$retry
source=$source
workflow=$workflow
tool-source=$published_tool
tool-lock-sha256=$lock
publisher-sha256=$ph
coordinator-sha256=$ch"

export GITHUB_RUN_ID=52832152845 GITHUB_RUN_ATTEMPT=1 GITHUB_WORKFLOW_SHA=$source
export RUNNER_TEMP="$work/child-new"
export from="$RUNNER_TEMP/compiler-parent/compiler-resume-plan-$retry/tools"
export dest="$RUNNER_TEMP/omega-compiler-tools/release"
mkdir -p "$from"
: > "$from/$pub"
printf '%s\n' "$profile" > "$from/profile"
cp "$record" "$from/origin"
set -- install "$parent" "$retry" "$source" "$workflow"
run_case missing-current-coordinator 1 cmp '' "$@"
: > "$from/$coord"
run_case bad-digest 1 'cmp sha256sum' '' "$@"
run_case wrong-current-parent 1 cmp '' install 7 "$retry" "$source" "$workflow"
printf '%s\n' wrong > "$from/profile"
run_case wrong-profile 1 '' '' "$@"
printf '%s\n' "$profile" extra > "$from/profile"
run_case extra-profile-line 1 '' '' "$@"
printf '%s\n' "$profile" > "$from/profile-link"
rm "$from/profile"
ln -s profile-link "$from/profile"
run_case linked-profile 1 '' '' "$@"
rm "$from/profile"
printf '%s\n' "$profile" > "$from/profile"
mv "$from/origin" "$from/original"
run_case missing-current-origin 1 '' '' "$@"
mv "$from/original" "$from/origin"
run_case reuse-current 0 'cmp sha256sum mkdir install' ready=true "$@"

printf 'Compiler attempt tools: %s mock cases passed.\n' "$cases"

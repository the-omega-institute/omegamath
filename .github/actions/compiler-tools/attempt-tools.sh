#!/bin/sh
set -eu

profile=compiler-tools-v0.3.16
tool_lock=0c17f670ef8a27b537bb0fd50a8743c2d21a39be65132732cb37d94315824c59
publisher=trureturing-compiler-publication
coordinator=compiler-release-coordinator
release="$RUNNER_TEMP/omega-compiler-tools/release"

legacy_pair() {
    # Protected Omega CD run 52812401600/1, job 163494976295.
    tool_source=78ba0277bc57634677888f55fb248a328ddc3459
    publisher_sha=73cfaf4cc0d9a59a0ad20fce5f20e87bcc18898957b7532d0c6a6f2e1533f183
    coordinator_sha=133c50c1c506ab06e2c440fc3acdb9024730d4bf2aac7e2671782b0868673369
}

published_pair() {
    # Official omegamath-dev-linux-x86_64 bundle, whose module keys leave out the package version.
    tool_source=be1a2bc1722b4238a96cf08efb52109a89e78349
    publisher_sha=1b9170748f3bc0a7bbdd10c3ab4c4aa943a1ae4cdc2c70b6727806727dcd4024
    coordinator_sha=60360f382c1a49d908f6cbb101713048b1e9084bd1a5070d69bfa190ec3a8bec
}

fail() {
    printf '%s\n' "$*" >&2
    exit 1
}

# Authenticate the tools against the digests fixed by the protected workflow.
check_pair() (
    test -d "$1" && test ! -L "$1" || exit 1
    cd "$1"
    for program in "$publisher" "$coordinator"; do
        test -f "$program" && test ! -L "$program" || exit 1
    done
    printf '%s  %s\n' "$publisher_sha" "$publisher" "$coordinator_sha" "$coordinator" |
        sha256sum -c -
)

origin() {
    printf '%s\n' "run=$1" "attempt=$2" "source=$3" "workflow=$4" \
        "tool-source=$tool_source" "tool-lock-sha256=$tool_lock" \
        "publisher-sha256=$publisher_sha" "coordinator-sha256=$coordinator_sha"
}

check_profile() (
    test -f "$1" && test ! -L "$1" || exit 1
    {
        IFS= read -r recorded && test "$recorded" = "$profile" || exit 1
        if IFS= read -r extra || [ -n "$extra" ]; then exit 1; fi
    } < "$1"
)

case "$1" in
    select)
        run=$2
        attempt=$3
        # Select one immutable artifact for each of the two expected names
        # before giving the IDs to download-artifact.
        observed=$(gh api --paginate --slurp \
            "repos/$GITHUB_REPOSITORY/actions/runs/$run/artifacts?per_page=100")
        printf '%s\n' "$observed" | jq -er \
            --arg run "$run" --arg repo "$GITHUB_REPOSITORY_ID" \
            --arg pin "generation-pin-$run" --arg plan "compiler-resume-plan-$attempt" '
            def unique($name):
                [.[] | .artifacts[] | select(.name == $name)]
                | if length == 1 then .[0] else error("expected one parent artifact: " + $name) end;
            def bound:
                (.id | type == "number" and . > 0) and .expired == false and
                ((.digest // "") | test("^sha256:[0-9a-f]{64}$")) and
                (.workflow_run.id | tostring) == $run and
                (.workflow_run.repository_id | tostring) == $repo and
                (.workflow_run.head_repository_id | tostring) == $repo and
                .workflow_run.head_branch == "dev" and
                ((.workflow_run.head_sha // "") | test("^[0-9a-f]{40}$"));
            unique($pin) as $p | unique($plan) as $r |
            if ($p | bound) and ($r | bound) and $p.id != $r.id and
                $p.workflow_run.head_sha == $r.workflow_run.head_sha
            then "ids=\($p.id),\($r.id)\nworkflow-sha=\($r.workflow_run.head_sha)"
            else error("parent pin and plan artifact bindings differ") end' >> "$GITHUB_OUTPUT"
        ;;
    stage)
        # The checkout-built pair remains optional for existing parent attempts.
        published=false
        if [ "$#" -eq 5 ]; then
            published=true
            published_pair
            case "$5" in /*/"$publisher") ;; *) fail 'Invalid published compiler tool path.' ;; esac
            release=${5%/*}
        else
            legacy_pair
        fi
        if [ "$3" != "$tool_source" ] || [ "$4" != "$tool_lock" ] ||
            ! check_pair "$release"; then
            if [ "$published" = true ]; then
                fail 'Published compiler tool pair does not match the pinned plan.'
            fi
            printf '%s\n' 'No pinned compiler tool pair to attach; workers will build from source.'
            exit 0
        fi
        tools="$RUNNER_TEMP/compiler-resume/tools"
        mkdir "$tools"
        install -m 0555 "$release/$publisher" "$release/$coordinator" "$tools/"
        origin "$GITHUB_RUN_ID" "$GITHUB_RUN_ATTEMPT" "$2" "$GITHUB_WORKFLOW_SHA" > "$tools/origin"
        if [ "$published" = true ]; then
            printf '%s\n' "$profile" > "$tools/profile"
        fi
        ;;
    install)
        tools="$RUNNER_TEMP/compiler-parent/compiler-resume-plan-$3/tools"
        required=false
        if [ -e "$tools/profile" ] || [ -L "$tools/profile" ]; then
            check_profile "$tools/profile" || fail 'Unknown parent compiler tool profile.'
            published_pair
            required=true
        else
            legacy_pair
        fi
        if [ -f "$tools/origin" ] && [ ! -L "$tools/origin" ] &&
            origin "$2" "$3" "$4" "$5" | cmp -s - "$tools/origin" &&
            check_pair "$tools"; then
            mkdir -p "$release"
            install -m 0555 "$tools/$publisher" "$tools/$coordinator" "$release/"
            printf '%s\n' 'ready=true' >> "$GITHUB_OUTPUT"
        elif [ "$required" = true ]; then
            fail 'Published parent compiler tool pair failed its attempt checks.'
        else
            printf '%s\n' 'No authenticated parent compiler tool pair; building from source.'
        fi
        ;;
    *)
        printf '%s\n' 'expected attempt-tools.sh select, stage or install' >&2
        exit 2
        ;;
esac

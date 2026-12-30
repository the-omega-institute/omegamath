#!/bin/sh
set -eu

# This pair comes from protected Omega CD run 52812401600/1, job 163494976295.
tool_source=78ba0277bc57634677888f55fb248a328ddc3459
tool_lock=0c17f670ef8a27b537bb0fd50a8743c2d21a39be65132732cb37d94315824c59
publisher=trureturing-compiler-publication
coordinator=compiler-release-coordinator
publisher_sha=73cfaf4cc0d9a59a0ad20fce5f20e87bcc18898957b7532d0c6a6f2e1533f183
coordinator_sha=133c50c1c506ab06e2c440fc3acdb9024730d4bf2aac7e2671782b0868673369
release="$RUNNER_TEMP/omega-compiler-tools/release"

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
        # The composite already verified these source and lock inputs before cargo.
        if [ "$3" != "$tool_source" ] || [ "$4" != "$tool_lock" ] ||
            ! check_pair "$release"; then
            printf '%s\n' 'No pinned compiler tool pair to attach; workers will build from source.'
            exit 0
        fi
        tools="$RUNNER_TEMP/compiler-resume/tools"
        mkdir "$tools"
        install -m 0555 "$release/$publisher" "$release/$coordinator" "$tools/"
        origin "$GITHUB_RUN_ID" "$GITHUB_RUN_ATTEMPT" "$2" "$GITHUB_WORKFLOW_SHA" > "$tools/origin"
        ;;
    install)
        tools="$RUNNER_TEMP/compiler-parent/compiler-resume-plan-$3/tools"
        if [ -f "$tools/origin" ] && [ ! -L "$tools/origin" ] &&
            origin "$2" "$3" "$4" "$5" | cmp -s - "$tools/origin" &&
            check_pair "$tools"; then
            mkdir -p "$release"
            install -m 0555 "$tools/$publisher" "$tools/$coordinator" "$release/"
            printf '%s\n' 'ready=true' >> "$GITHUB_OUTPUT"
        else
            printf '%s\n' 'No authenticated parent compiler tool pair; building from source.'
        fi
        ;;
    *)
        printf '%s\n' 'expected attempt-tools.sh select, stage or install' >&2
        exit 2
        ;;
esac

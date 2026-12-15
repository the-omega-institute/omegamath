# OmegaMath maintainer guide

**English** | [简体中文](USAGE.zh-CN.md)

See the [OmegaMath home page](../README.md) to build and import the library. This guide covers repository tools, pull requests and updates.

## First setup

Run `mise trust` and `mise run harness-setup` from the repository root. Setup verifies the pinned platform assets, binds the tools in this checkout and refreshes the root guide. Check Rust 1.100.1 and Verus 0.2026.12.06.d8ac11a with `mise current`. Install the Lean version specified in `lean-toolchain`.

<a id="rust-contracts"></a>

## Rust contracts

Commit changes in a worktree created by `chrono-worktree start`, then run `mise run harness-check`. Locally and in CI, [FILEMAP](FILEMAP.json) selects operations from the [project registry](projects.json). Reports go to `.chrono-harness/state/`. Missing registrations, missing postconditions and failed proofs cause a nonzero exit.

`tools/audit` selects the strict and Mathlib checks and compares declarations. `tools/initport` consumes the audit library’s module information to generate and audit Lean objects. `tools/ci` selects the Git range and checks cache and release inputs. Verus uses the same Rust 2024 module tree as the application. It starts at `tools/audit/src/lib.rs`, `tools/initport/src/main.rs` and `tools/ci/src/main.rs`. The check compares the compiler’s source list with the registered files. A file appearing in this list does not mean that every function in it has been proved. The registration judge checks production functions for `ensures` and the scheduled proof. Verus runs with `--no-cheating --no-external-by-default`. Functions marked with `// verus-boundary` have source fingerprints. File access, subprocesses, compiler interfaces and data transformations also depend on behavior tests. The Lean kernel still checks mathematical proofs.

This repository adopts all upstream rules by default. Select rules by ID in `.chrono-harness/rules.json`. After setup, read the selected rules and local instructions in [CLAUDE.md](../CLAUDE.md). See also [Instruction sources and licensing](../docs/licenses/methodology-attribution.md).

## Save tool versions

After first setup, run Copier in a clean Git working tree. This example selects the latest preview by default, keeps `chrono-pr` on the latest stable release and pins `chrono-diagnostics` to `v0.1.0`. Other selected tools follow the repository default.

```sh
uvx --from copier==9.19.1 copier update --defaults --vcs-ref :current: \
  --answers-file .chrono-harness/template-answers.yml \
  -d tool_install_channels=preview \
  -d 'tool_versions={"chrono-pr":"stable","chrono-diagnostics":"v0.1.0"}'
mise run harness-setup
```

Commit the updated Copier answers and generated files together so other checkouts and CI use the same selections. In `tool_versions`, use tool command names as keys and `stable`, `preview` or exact release tags as values. Set `tool_install_channels` to `pinned` to read the repository’s [pinned recipe](../.config/mise/conf.d/chrono-harness.toml).

For a one-time preview of all selected organization tools, run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` at the repository root. The next ordinary `mise run harness-setup` uses the saved overrides and repository default again. `CHRONO_TOOL_CHANNEL` also accepts `stable` or a full tag. Every selected tool must provide the requested release. Run `mise current` to see the installed versions.

To disable a tool, set `disable_tools = ["http:chrono-cache"]` under `[settings]` in the mise configuration and run setup again.

## Pull requests and roadmap

Run `mise exec -- chrono-pr pr-reminders` to see local reminders, then query GitHub with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA`.

Configure the repository, target branch, required checks and timeouts in `.chrono-harness/pr.json`.

Open a GitHub issue to use the repository roadmap. The issue and milestone workflow follows the default branch. Set `version` in `.chrono-harness/release.json` to group issues by release.

## Retain local check results

If your runner stores the original local check results, complete first setup and commit the host configuration before running the following command at the repository root. Then run `mise run harness-setup` again and commit the generated retention policy.

```sh
uvx --from copier==9.19.1 copier update --defaults --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml -d local_check_retention=true
```

To expire the last successful full local report too, add `-d 'expire_local_check_slots=[".chrono-harness/state/collection/check.json"]'` to the same command. Replace the example path with the registered report path. The list defaults to empty. Move results you need long term to durable storage before they expire.

## Dependency updates

Repositories created from the GitHub template check GitHub Actions dependencies daily and target the current default branch. Enable **Allow auto-merge** in repository settings and require the actual PR status checks on that branch so Dependabot PRs merge automatically after checks pass.

In a new repository, run `mise run harness-setup` and commit the generated repository and branch settings before changing dependency updates. Copier accepts a native Dependabot v2 update list in `dependabot_updates`. Each entry specifies `package-ecosystem`, `directory` or `directories`, and `schedule`. For example, change `schedule.interval` from `daily` to `weekly`. Put the complete list under the top-level key `dependabot_updates` in `updates.yml` and run the following command.

```sh
uvx --from copier==9.19.1 copier update --defaults --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --data-file updates.yml
```

Set `dependabot_auto_merge: false` in the data file to keep update PRs for manual merging. Set `dependabot_updates: []` to disable scheduled version updates. Review and commit changes to `.github/dependabot.yml`, `.github/workflows/dependabot-auto-merge.yml` and the template answers. Manage security updates separately in GitHub repository settings.

[FILEMAP.json](FILEMAP.json) records individual files. The Lean library and kernel audit use the toolchain selected by `lean-toolchain`. See [Architecture and verification](../src/README.md) for checks and [Release files and responsibilities](release-files.md) for release operations.

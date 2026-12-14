# OmegaMath maintainer guide

**English** | [简体中文](USAGE.zh-CN.md)

See the [OmegaMath home page](../README.md) to build and import the library. This guide covers repository tools, pull requests and updates.

## First setup

Run `mise trust` and `mise run harness-setup` from the repository root. By default, each installation queries GitHub Releases for the selected tools, picks the latest stable releases by publication time and checks each download’s SHA-256 for the current platform. The same channels work on branches and detached commits. Rust and Verus use the versions paired by the template.

After a successful selection, `.chrono-harness/state/tool-selection/versions.toml` records the versions and SHA-256 digests for Linux and macOS. The checkout’s `.config/mise/conf.d/selected-chrono-harness.toml` supplies the download URLs to mise. If a GitHub page cannot be read, the installer exits and preserves the last successful selection.

First setup uses Git, mise and system commands. The template identifies the GitHub repository and default branch from `origin`, then runs `prepare-template` with the verified `chrono-host-bootstrap`. If you disabled that tool, setup installs a temporary copy from the bundled recipe, verifies its digest and removes it after use. See [First setup verification](verification/README.md).

This repository adopts all upstream rules by default. Select rules by ID in `.chrono-harness/rules.json`. After setup, read the selected rules and local instructions in [CLAUDE.md](../CLAUDE.md). See also [Instruction sources and licensing](licenses/methodology-attribution.md).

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

`chrono-pr` uses `origin` for the repository and target branch. The platform event or remote Git HEAD identifies the default branch. Configure required checks and timeouts in `.chrono-harness/pr-policy.json`.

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

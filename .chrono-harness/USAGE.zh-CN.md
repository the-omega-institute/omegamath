# OmegaMath 维护者使用说明

[English](USAGE.md) | **简体中文**

从 [OmegaMath 首页](../README.zh-CN.md)了解如何构建和导入数学库。本页介绍如何配置仓库工具、查询 PR 和管理更新。

## 首次设置

在仓库根目录运行 `mise trust` 和 `mise run harness-setup`。安装程序读取固定版本和平台摘要，绑定本次检出的工具并更新根指南。用 `mise current` 核对 Rust 1.100.1 和 Verus 0.2026.12.06.d8ac11a。Lean 使用 `lean-toolchain` 指定的版本。

<a id="rust-contracts"></a>

## Rust 程序与契约

在 `chrono-worktree start` 创建的工作树中提交变更，运行 `mise run harness-check`。本地和 CI 按 [FILEMAP](FILEMAP.json) 选择 [项目登记](projects.json) 中的操作。测试报告在 `.chrono-harness/state/`。未登记的文件、缺少后置条件和证明失败会使检查失败。

`tools/audit` 选择严格端与 Mathlib 检查并比较声明。`tools/initport` 生成和审计 Lean 对象，读取审计库提供的模块信息。`tools/ci` 选择 Git 范围，校验缓存和发布输入。Verus 从 `tools/audit/src/lib.rs`、`tools/initport/src/main.rs` 和 `tools/ci/src/main.rs` 进入应用的 Rust 2024 模块树。检查会核对编译器实际读取的文件和登记清单。文件出现在清单中不代表其中所有函数都已证明。登记判官检查生产函数的 `ensures` 与证明计划。Verus 使用 `--no-cheating --no-external-by-default`。带 `// verus-boundary` 的函数由摘要约束，文件读写、子进程、编译器接口和数据转换还依赖行为测试。Lean 定理仍由内核检查。

本仓默认接纳全部上游规则，可在 `.chrono-harness/rules.json` 按 ID 选择。安装后即可从根 [CLAUDE.md](../CLAUDE.md) 阅读本仓选中的规则与追加说明。另见[指令来源与许可](../docs/licenses/methodology-attribution.zh-CN.md)。

## 保存各工具的版本选择

首次准备完成后，在干净的 Git 工作区运行 Copier 更新。下面的命令把仓库默认值设为最新测试版，让 `chrono-pr` 跟随最新正式版，并把 `chrono-diagnostics` 固定到 `v0.1.0`。其余已选工具跟随仓库默认值。

```sh
uvx --from copier==9.19.1 copier update --defaults --vcs-ref :current: \
  --answers-file .chrono-harness/template-answers.yml \
  -d tool_install_channels=preview \
  -d 'tool_versions={"chrono-pr":"stable","chrono-diagnostics":"v0.1.0"}'
mise run harness-setup
```

把 Copier 更新的答案和生成文件一并提交，其他检出和 CI 就会使用相同的选择。`tool_versions` 的键是工具命令名，每个值都可以是 `stable`、`preview` 或精确的发行标签。`tool_install_channels` 还支持 `pinned`，用来读取仓库的固定配方。[固定配方](../.config/mise/conf.d/chrono-harness.toml)

要临时让全部已选组织工具跟随最新测试版，在仓库根目录运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`。下次运行普通的 `mise run harness-setup` 会再次采用保存的逐工具选择和仓库默认值。`CHRONO_TOOL_CHANNEL` 也接受 `stable` 或完整标签；每个已选工具都须提供对应发行。用 `mise current` 查看实际安装的版本。

在 mise 配置的 `[settings]` 中设置 `disable_tools = ["http:chrono-cache"]` 可停用对应工具，再次运行安装即生效。

## PR 和路线图

用 `mise exec -- chrono-pr pr-reminders` 查看本地提醒，再运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` 查询 GitHub。

`chrono-pr` 的仓库和目标分支来自 `origin`。平台提供的事件或 Git 远端 HEAD 决定默认分支。PR 查询的必需检查与时限可在 `.chrono-harness/pr.json` 配置。

新建 GitHub Issue 即可使用随仓路线图。默认的 Issue 和里程碑工作流跟随本仓默认分支；登记 `.chrono-harness/release.json` 的 `version` 后，路线图可按该版本归集事项。

## 保留本地检查结果

如果仓库由运行器保管本地检查原件，可在首次设置并提交宿主配置后，从仓库根目录运行以下命令。选装后再次运行 `mise run harness-setup`，将生成的宿主保留策略提交到仓库。

```sh
uvx --from copier==9.19.1 copier update --defaults --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml -d local_check_retention=true
```

若最后一次成功的本地完整检查报告也应到期，在同一条命令加上 `-d 'expire_local_check_slots=[".chrono-harness/state/collection/check.json"]'`，将示例路径换成本仓登记的实际报告路径。默认列表为空。需要长期使用的结果应在窗口内转入持久存储。

## 依赖更新

从绿色按钮新建的仓库每天检查 GitHub Actions，并将更新目标设为仓库当前的默认分支。在 GitHub 仓库设置中开启 **Allow auto-merge**，并为该分支指定实际 PR 状态检查为必需，Dependabot PR 便会在检查通过后自动合并。

在新仓运行首次 `mise run harness-setup`，提交生成的仓库和分支设置，再调整依赖更新。Copier 的 `dependabot_updates` 接受原生 v2 更新列表。每项使用 `package-ecosystem`、`directory` 或 `directories` 和 `schedule`。例如，可将现有 `schedule.interval` 从 `daily` 改为 `weekly`。将完整列表写入 YAML 文件 `updates.yml`，顶层字段为 `dependabot_updates`，然后运行以下命令。

```sh
uvx --from copier==9.19.1 copier update --defaults --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --data-file updates.yml
```

要保留依赖更新 PR 并手动合并，在数据文件中设置 `dependabot_auto_merge: false`。要停用定期版本更新，设置 `dependabot_updates: []`。检查并提交生成的 `.github/dependabot.yml`、`.github/workflows/dependabot-auto-merge.yml` 和模板答案的变更。GitHub 的安全更新可在仓库设置中单独管理。

逐文件登记见 [FILEMAP.json](FILEMAP.json)。Lean 库与内核审计使用 `lean-toolchain` 选择的工具链，具体检查见[架构与验证说明](../src/README.zh-CN.md)。发布维护者可查阅[发布文件与职责](release-files.zh-CN.md)。

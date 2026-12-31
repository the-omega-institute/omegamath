# OmegaMath 发布文件与职责

[English](release-files.md) | **简体中文**

OmegaMath 发布维护者负责这些文件。待 `dev` 上的源码提交通过独立的完整检查后，维护者启动发布。下游 Lake 项目使用发布结果中的固定源码提交和归档摘要。

安装和发布步骤见[发布指南](../docs/release.zh-CN.md)。

| 文件 | 输入与依赖 | 操作与使用方 | 成本 |
| --- | --- | --- | --- |
| `.github/workflows/check.yml` | 固定的 GitHub 候选和基线、Lean 工具链、根 Lake 包、`checks/mathlib` 固定版本与对照输入 | 执行选定的公开包检查与对照。完整的 dev 检查成功后，为发布维护者暂存 Linux x86_64 ZIP，并为 CI 写入 Actions 缓存。 | 每次符合条件的尝试暂存一份 ZIP 七天，传输时间未知。 |
| `tools/ci/src/snapshot.rs` | OmegaMath 和对照工作区的 Lake 编译产物、Cargo 目标目录、平台与工具链输入、源码 SHA 和 CI 尝试编号 | 为 CI 打包可复用的编译产物，为发布作业核对来源。从 Actions 或先前发布中恢复兼容产物，不可用时从头构建。 | 每份 ZIP 小于 2 GiB，托管环境中的打包和恢复时间未知。 |
| `tools/ci/src/delta.rs` | GitHub 事件载荷、检出提交 SHA 和固定的 Git 比较端点 | 写出变更路径，为 `check.yml` 选择适用的公开包、对照和 CI 脚本检查。对照源码或固定版本的变化会触发完整对照。 | 每个有基线的候选执行一次 Git 差异比较。 |
| `tools/ci/src/version_scope.rs` | 固定的 Git 比较端点及其根 Lake 配置 | 为 `check.yml` 和登记的库检查共同判断规范的纯版本变更。库检查据此对纯版本更新省去严格库审计。 | 按需执行 Git 差异比较和配置读取。 |
| `tools/ci/src/tests.rs` | 变更选择器和模拟的 Git 命令及其结果 | 为 `check.yml` 核对检出身份、完整与局部检查的选择、对照和公开包构建输入的变化。 | 本地 Rust 单元测试。 |
| `.github/workflows/release.yml` | 派发工作流的 SHA、独立核验的源码 SHA、`dev` 上成功的完整 `check.yml` 运行及尝试编号、固定版本的 Actions 和原生 Linux arm64 构建机 | 从 `dev` 派发测试版和候选版（RC），再从指向已验收 RC 提交的 `main` 派发正式版。发布作业读取门控指定的 CI 产物和离线构建的 Lake 归档。 | Lake 归档暂存七天，候选版下载一份 CI 产物。 |
| `tools/ci/src/build.rs` | 公开源码、根 Lake 配置和依赖锁、按 `lean-toolchain` 安装的 Lean、Linux 网络命名空间或 macOS 沙盒 | 从检出根目录用 `--public` 执行 CI 构建和下游导入，或传入一个新的绝对输出目录以打包并验证原生归档。两种模式均在干净工作区离线运行，失败时返回非零退出码。发布作业使用已验证的 Linux arm64 归档。 | v0.2.0 的 Linux 归档占 40,648,570 字节。 |
| `tools/ci/src/release.rs` | GitHub Actions 运行及尝试编号、源码提交、暂存或已发布的 Lake 归档和 CI ZIP、标准 GitHub Actions 令牌 | 核对完整检查与缓存上传步骤，把两个摘要和兼容性标识写入清单。核对下游 Lake 项目和 CI 使用的标签、发布资产。 | 每次新发布上传三个文件，正式版下载全部三个 RC 文件。 |
| `tools/ci/src/tests.rs` | 发布门控、模拟的 Actions 运行、作业及步骤记录、ZIP 测试数据和模拟的 RC 下载 | 验证缓存缺失、过期、重复或不匹配时会拒绝发布，核对草稿恢复及 RC 转正式版的字节一致性。 | 本地 Rust 单元测试。 |
| `docs/release.md` 和 `docs/release.zh-CN.md` | Lake 配置和工作流的发布资产 | 为维护者和使用方说明如何派发发布、在下游固定版本并验证归档。 | 无执行成本。 |
| `.chrono-harness/release-files.md` 和 `.chrono-harness/release-files.zh-CN.md` | 发布工作流、脚本和文档 | 为发布维护者登记发布操作及其使用方。 | 无执行成本。 |
| `src/OmegaBuild/Plan.lean` | 固定版本的 Lean 内核、官方编译后的导入模块和后端标记 | 为下游任务生成有序的后端选择结果和传递公理证据。公开包构建和完整对照都会运行该程序。 | 取决于请求的导入闭包。 |
| `tools/audit/src/check.rs` | 固定版本的严格和参考构建、公开的后端规划器及下方 Lean 测试数据 | 执行已登记的完整 Omega 检查，在数学库对照前运行规划器回归测试。 | 包括编译小型测试数据并调用一次规划器。 |
| `checks/mathlib/fixtures/backend-plan/PlannerFixture.lean` | 根包的标记命令和固定版本的 Lean | 为完整检查提供编译后的构造器循环依赖和隐藏公理依赖。 | 一个 Lean 模块。 |
| `checks/mathlib/fixtures/backend-plan/Check.lean` | 测试数据产物、规划器和 Lean 公开的 `collectAxioms` | 用 Lean 核对有序的规划器输出，覆盖构造器循环依赖、私有定理和不透明声明的依赖。 | 调用一次 Lean。 |

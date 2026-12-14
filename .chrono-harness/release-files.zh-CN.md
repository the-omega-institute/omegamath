# OmegaMath 发布文件与职责

[English](release-files.md) | **简体中文**

OmegaMath 发布维护者负责这些文件。待 `dev` 上的源码提交通过独立的完整检查后，维护者启动发布。下游 Lake 项目使用发布结果中的固定源码提交和归档摘要。

安装和发布步骤见[发布指南](../docs/release.zh-CN.md)。

| 文件 | 输入与依赖 | 操作与使用方 | 成本 |
| --- | --- | --- | --- |
| `.github/workflows/check.yml` | 固定的 GitHub 候选和基线、Lean 工具链、根 Lake 包、`checks/mathlib` 固定版本与对照输入 | 生成 PR 必需检查结果和发布维护者所需的独立源码检查结果。按选择离线构建和导入公开包，只在对照工作区恢复 Mathlib。 | 在 macOS arm64 上，缓存已就绪时，本地检查输入是否仍为最新用时 29.7 秒。CI 下载缓存和对照所需时间未知。 |
| `.github/scripts/omega-ci-delta.py` | GitHub 事件载荷、检出提交 SHA 和固定的 Git 比较端点 | 写出变更路径，为 `check.yml` 选择适用的公开包、对照和 CI 脚本检查。对照源码或固定版本的变化会触发完整对照。 | 每个有基线的候选执行一次 Git 差异比较。 |
| `.github/scripts/test-omega-ci-delta.py` | 变更选择器和模拟的 Git 命令及其结果 | 为 `check.yml` 核对检出身份、完整与局部检查的选择、对照和公开包构建输入的变化。 | 本地 Python 单元测试。 |
| `.github/workflows/release.yml` | 派发工作流的 SHA、独立核验的源码 SHA、`dev` 上成功的完整 `check.yml` 运行及尝试编号、固定版本的 Actions 和原生 Linux arm64 构建机 | 从 `dev` 派发候选版（RC），再从 RC 标签派发正式版。为发布作业暂存 Linux 归档七天。 | 托管原生构建的用时和存储成本未知。 |
| `.github/scripts/omegamath-release-build.sh` | 公开源码、根 Lake 配置和依赖锁、按 `lean-toolchain` 安装的 Lean、Linux 网络命名空间或 macOS 沙盒 | 从检出根目录用 `--public` 执行 CI 构建和下游导入，或传入一个新的绝对输出目录以打包并验证原生归档。两种模式均在干净工作区离线运行，失败时返回非零退出码。发布作业使用已验证的 Linux arm64 归档。 | v0.2.0 的 Linux 归档占 40,648,570 字节。 |
| `.github/scripts/omegamath-release.py` | GitHub Actions 运行及尝试编号、源码提交、暂存或已发布的 Linux arm64 RC 归档和标准 GitHub Actions 令牌 | 核对独立 CI，发布版本，再读回标签和 SHA-256 摘要。下游项目使用已发布的清单和 Linux 归档。 | 每次新发布时，每项资产上传一次。正式版还需下载一次 RC 资产。 |
| `.github/scripts/test-omegamath-release.py` | 发布门控、模拟的 Actions 运行、作业及步骤记录，以及模拟的 RC 下载 | CI 核对完整检查门控、只有一份 Linux arm64 归档，以及 RC 转正式版时字节保持一致。 | 本地 Python 单元测试。 |
| `docs/release.md` 和 `docs/release.zh-CN.md` | Lake 配置和工作流的发布资产 | 为维护者和使用方说明如何派发发布、在下游固定版本并验证归档。 | 无执行成本。 |
| `.chrono-harness/release-files.md` 和 `.chrono-harness/release-files.zh-CN.md` | 发布工作流、脚本和文档 | 为发布维护者登记发布操作及其使用方。 | 无执行成本。 |
| `src/OmegaBuild/Plan.lean` | 固定版本的 Lean 内核、官方编译后的导入模块和后端标记 | 为下游任务生成有序的后端选择结果和传递公理证据。公开包构建和完整对照都会运行该程序。 | 取决于请求的导入闭包。 |
| `src/OmegaChecks/check.py` | 固定版本的严格和参考构建、公开的后端规划器及下方 Lean 测试数据 | 执行已登记的完整 Omega 检查，在数学库对照前运行规划器回归测试。 | 包括编译小型测试数据并调用一次规划器。 |
| `checks/mathlib/fixtures/backend-plan/PlannerFixture.lean` | 根包的标记命令和固定版本的 Lean | 为完整检查提供编译后的构造器循环依赖和隐藏公理依赖。 | 一个 Lean 模块。 |
| `checks/mathlib/fixtures/backend-plan/Check.lean` | 测试数据产物、规划器和 Lean 公开的 `collectAxioms` | 用 Lean 核对有序的规划器输出，覆盖构造器循环依赖、私有定理和不透明声明的依赖。 | 调用一次 Lean。 |

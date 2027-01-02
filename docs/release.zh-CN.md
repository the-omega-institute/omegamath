# OmegaMath 发布指南

[English](release.md) | **简体中文**

使用完整的 Git 提交哈希固定 OmegaMath 源码，使用 SHA-256 摘要固定 Lake 归档。两项都记录在发布页的 `omegamath-release.json` 文件里。请使用同一份清单指定的工具链。根目录的 Lake 依赖锁中没有外部包。

从 v0.2.1 开始，每次发布只提供一份 Lake 归档 `omegamath-aarch64-unknown-linux-gnu.tar.gz`。Linux arm64 CI 使用固定的 Lean 工具链离线构建。归档包含编译后的 Lean 模块、生成的 C 源码和 Linux 原生可执行程序 `omegaBackendPlan`。Linux arm64 和 macOS arm64 用户共用这份归档。独立的 `checks/mathlib` 工作区使用 Mathlib 核对接口。[查看 OmegaMath 发布版本](https://github.com/the-omega-institute/omegamath/releases)

发布工作流还为 OmegaMath CI 提供 `omegamath-ci-linux-x86_64.zip`。Actions 缓存不可用时，CI 可以复用先前版本中兼容的 ZIP。清单的 `ci_cache_key` 记录兼容性标识，`assets` 按文件名分别记录两个文件的摘要。下游 Lake 用户只需 arm64 归档及其摘要。

## CI 如何恢复编译产物

PR 的 Omega 检查以受验合成提交的第一父提交为基线。向 `dev`、`main` 或其他受保护分支推送时，比较事件里的前后提交。首次推送受保护工作分支时，若能在已获取的 `dev` 历史中确定唯一共同祖先，就用它作基线。普通非保护工作分支在创建 PR 后自动执行 Omega 检查。单独修改对照模块或产品见证时，由审计器确定受影响的范围。缓存和 CI 驱动改动检查受影响的恢复与安装入口。发候选版仍需要独立的完整检查，可在 `dev` 上手动触发。

Omega 检查与公开包的离线构建是两个并行作业：`Omega check (EVENT)` 和 `Public package (EVENT)`。两者从相同的提交各自选择检查范围，互不读取对方的产物。PR 上的必需检查 `check` 只在两个作业都成功时通过。发布所用的运行中，两个作业都必须成功。

日常运行时，`check.yml` 分别恢复固定版本的 Rust 和 Lean 工具链、Cargo 下载包及 Mathlib 依赖的编译产物。缓存键包含运行平台和对应的工具链版本或锁文件。只有本仓 `dev` 的推送和在 `dev` 上手动触发的运行可以写入这些工具链和依赖缓存。作业选择检查范围之前，按[登记的缓存输入](../.chrono-harness/ci/ordinary-cargo-cache.json)恢复经验证的 Cargo 驱动编译产物，并继续执行锁定构建、检查源码时效。只有受保护 `dev` 推送中实际成功的驱动构建可以保存该产物。指定发布标签时跳过所有 Actions 缓存读写。

文件检查从现有 mise 配方读取 Rust 版本。宿主安装器保留 Rustup 的官方下载归档，由 Rustup 安装时校验组件。[文件检查缓存配置](../.chrono-harness/ci/build-cache.json)按精确键恢复 Cargo 下载包和 Lean 安装目录，按兼容键恢复 Rust 编译产物并检查源码时效。仅受保护 `dev` 推送中实际生成且经验证的产物可以保存。适用检查及其原始结果仍由 FILEMAP 与登记的判官确定。

在 `checks/mathlib` 解析固定依赖后，驱动通过 [lean-build-cache](https://github.com/the-omega-institute/lean-build-cache) 让 Lake 检查 `Mathlib` 是否需要重编。命中时跳过下载，缺项时执行 `lake exe cache get`。两条路径都要求 `lake --no-cache --no-build build @mathlib/+Mathlib:olean` 成功后才进行对照。探测失败或超时会终止作业。

CI 归档不可用时，根工作区通过共享工具读取已晋升的 `lean-modules-<source>` 索引。按当前模块编译键和受影响目标选择分片，从 Actions 缓存或经核对的 Release 恢复，并通过 Lake 禁补编检查已恢复模块。未命中时继续所需编译。

普通 Omega 检查也通过 lean-build-cache 复用比较、Portable Common、InitPort 和根原生可执行文件的精确产物。缓存键分别绑定实际 Lake 配置、选定目标及有效的编译或生成输入。`lakefile.toml` 中的包版本不参与编译，所以只改版本号时，主库模块分片、CI 编译归档、原生可执行文件与 InitPort 产物的键都不变。读端核对受保护 dev 推送的成功作业、运行尝试、上传步骤和产物摘要，再将精确收据交给共享工具。Lake 禁补编复核选定目标，或由 InitPort 的实际消费者在私有目录核对生成库。缺项或产物被拒时照常构建。受保护写端在正常检查和固定输入核对都成功后上传新产物。

Linux x64 CI 还在既有 CI 归档内保留有容量上限的 Portable Hosted 本地 Lake 编译缓存。其编译键包含当前投影输入的所有文件及私有编译分片。命中后继续执行正常的 trace 核对和独立审核。

文件检查选中库测试时，输入准备按缓存发布器固定的源码构建读端。读端无需 GitHub 凭据即可读取公开 Release 分片，Lake 在现有 `lake build` 和 `lake test` 之前复核恢复的模块。升级编译缓存时，应同步更新[读端修订](../.chrono-harness/ci/github.json)和[发布器修订](../.github/actions/compiler-tools/action.yml)。

受保护的 `dev` 缓存发布工作流沿用 gln 的编译计划器、分片 worker 和协调器。在 `cache-release` 部署环境登记固定源和运行尝试，暂存候选索引，独立精确恢复验收后晋升，并记录本次发布结果。工具链和发布工具的锁定 Cargo 编译均使用按平台区分的缓存。下文产品发行仍采用独立全量检查与离线产品验收。

`check.yml` 先用当前源码编译驱动并选择检查范围。需要 Lean 的作业依次查同一提交、相同完整兼容键和相同 Lake 编译键。驱动核对本仓 `dev` 上的成功运行、尝试号及产物名中的 SHA-256。该次运行要么通过完整检查并把 ZIP 暂存为 `omega-ci-build-ATTEMPT-SHA256`，要么通过受影响检查、两套库都已完整编译，并把摘要登记为 `omega-ci-affected-ATTEMPT-SHA256`。发布只接受前一种。完整键不同时，从固定来源与候选的 Git 树重新计算兼容键。CI、InitPort 的 Rust 驱动或审计探针变化，且其余编译输入一致时，只解包两套 Lake 构建目录，使用本次编译的 Cargo 驱动。未命中或核对失败时，驱动按发布时间从新到旧读取非草稿版本（包括 RC）的清单，校验完整键相容版本的标签提交、资产摘要和 ZIP 中的来源。日志会显示 `CI build restored from Actions`、`CI build restored from Release` 或 `Cold CI build`。无可用产物时照常编译。

兼容键包含平台、工具链、构建配置、依赖锁、C 源码和 Rust 代码，不含 Lean 模块和 Markdown 说明，因此新增模块后归档仍然可用。Lake 按内容比较所请求的模块及其导入，编译新增、修改过的模块及其下游。解包前，驱动列出自生产提交以来删除或改名的模块，并略过它们的全部产物。本地历史中找不到该提交时不恢复归档。ZIP 包含 `.lake/build`、`checks/mathlib/.lake/build` 和共享的 `tools/ci/target`，不含 `omega-checks` 报告、第三方依赖目录和临时投影。归档须小于 2 GiB，解包上限为 8 GiB、250,000 个文件。隔离解包失败时放弃该副本，安装阶段的磁盘错误会阻止检查使用部分产物。离线用户包仍从干净目录构建。当前审计和 Verus 检查独立执行。

## 下游安装

在空目录中，将发布清单的 `toolchain` 字段值写入 `lean-toolchain`，把下面的配置保存为 `lakefile.toml`，用 `source` 中的完整提交哈希替换占位符。已有项目只需追加 `[[require]]` 段，并使用相同的工具链。

~~~toml
name = "consumer"

[[require]]
name = "omegamath"
git = "https://github.com/the-omega-institute/omegamath"
rev = "FULL_OMEGAMATH_SOURCE_SHA"
~~~

首次安装和更换版本时，运行 `lake update` 并提交生成的 `lake-manifest.json`。把[首页证明](../README.zh-CN.md#构建和导入)保存为 `Consumer.lean`，保留 `prelude` 和唯一的导入。追加下面两行，核对 `a = 2`、`k = 3` 时等式两边都输出 `36`。

~~~lean
#reduce ((2 : Omega.Nat).mul 3).mul ((2 : Omega.Nat).mul 3)
#reduce ((2 : Omega.Nat).mul 2).mul ((3 : Omega.Nat).mul 3)
~~~

### 从源码构建

这个最小工程没有默认构建目标。先指定要导入的模块，再单独编译消费文件。

~~~sh
lake --no-cache build +OmegaMath.Data.Nat
lake env lean Consumer.lean
~~~

导入总入口 `OmegaMath` 时，构建目标用 `+OmegaMath`。像 `OmegaMath.Data.BitWord` 这样仅支持官方后端的专题，需要单独构建并导入该模块。

### 安装归档

要复用发布归档，请跳过上面的源码构建。使用全新的包构建目录，按下游固定的 SHA-256 核对所选标签的归档。

~~~bash
set -euo pipefail

# Set these from the downstream dependency and asset pins.
: "${OMEGAMATH_TAG:?}" "${OMEGAMATH_SOURCE:?}" "${OMEGAMATH_ARCHIVE_SHA256:?}"

lake env true
pkg=.lake/packages/omegamath
repo=https://github.com/the-omega-institute/omegamath
archive=omegamath-aarch64-unknown-linux-gnu.tar.gz
test "$(git -C "$pkg" rev-parse HEAD)" = "$OMEGAMATH_SOURCE"

download=$(mktemp -d)
trap 'rm -rf -- "$download"' EXIT
curl --fail --silent --show-error --location \
  "$repo/releases/download/$OMEGAMATH_TAG/$archive" --output "$download/$archive"
printf '%s  %s\n' "$OMEGAMATH_ARCHIVE_SHA256" "$download/$archive" | shasum -a 256 -c -

build="$pkg/.lake/build"
test ! -e "$build"
mkdir -p "$build"
platform="$(uname -s)-$(uname -m)"
case "$platform" in
  Linux-aarch64) tar -xzf "$download/$archive" -C "$build" ;;
  Darwin-arm64) tar -xzf "$download/$archive" -C "$build" --exclude '*.c.o*' ./lib/lean ./ir ;;
  *) echo "Expected Linux arm64 or macOS arm64" >&2; exit 1 ;;
esac

lake --no-cache --no-build build \
  @omegamath/OmegaInit @omegamath/OmegaMathlib @omegamath/OmegaMath @omegamath/OmegaBuild
if [ "$platform" = Linux-aarch64 ]; then
  lake --no-cache --no-build build @omegamath/omegaBackendPlan
else
  lake --no-cache build @omegamath/omegaBackendPlan
fi
lake env lean Consumer.lean
"$build/bin/omegaBackendPlan" "$(lake env printenv LEAN_PATH)" OmegaMath.Data.Nat
~~~

摘要取清单中 `sha256:` 后面的 64 个十六进制字符。在 Linux arm64 上，Lake 复用归档内的可执行程序。在 macOS arm64 上，Lake 使用归档中的 C 源码编译规划器的原生目标文件，链接成本机可执行程序。两行 `36` 之后，规划器应输出 `{"declarations":[],"mathlibOnly":{}}`，表示所查模块没有仅限官方后端的标记。[严格内核重放](../src/README.zh-CN.md)另行核验。

## 发布流程

基础版本取自 `lakefile.toml`。不兼容升级递增主版本号，例如从 1.x.x 升到 2.x.x。兼容升级保留主版本号，递增次版本号。从 `dev` 发布候选版 `vVERSION-rc.N` 和测试版 `vVERSION-test.N`，其中 `N` 是正整数，每次发布使用新编号。只有通过验收的候选版才能从 `main` 晋升为正式版 `vVERSION`。

验收恢复时，在同一源码上触发 `check.yml`，把 `restore_release` 设为已发布的标签。此次运行跳过 Actions 编译缓存，指定版本的缓存必须成功恢复，然后执行完整检查，不再写入新的编译缓存。日常 CI 将该输入留空。固定整份 JSON 回执的下游在升级时需复制完整的新清单，包括 CI 字段。

确认目标提交已合入 `dev`，且该提交的 `check.yml` 同一作业中 `Run full Omega check` 和 `Stage Omega CI build for release` 两个步骤均成功，再触发 `release.yml`。可以使用成功的 `dev` 推送运行。如果推送时只检查了受影响的范围，或暂存的 ZIP 已过期，请在 `dev` 上为相同源码手动触发 `check.yml` 并等待完成。提供完整的源码提交哈希、成功的运行 ID 和尝试编号。发布门控要求该次尝试有且仅有一份未过期的 `omega-ci-build-ATTEMPT-SHA256` 产物，其中的摘要对应 Actions 产物内的 ZIP 文件。缺失或重复时，候选版流程在原生构建前停止。

发布检查使用触发时指定的工作流版本。即使完整检查后 `dev` 已前移，候选版仍取指定源码中的版本和工具链。工作流核对源码、运行和尝试编号，再检出该源码，在 `ubuntu-24.04-arm` 上构建归档。运行器在干净的工作区中断网构建，确认根依赖锁没有外部包。它将归档解压到新的下游工作区，导入每个编译好的模块并运行解压出的规划器。

发布作业复用按平台区分的固定 Rust 工具链与 Cargo 下载缓存。ARM64 构建还恢复固定的 elan 和 Lean 安装，并通过与 CI 相同的安装入口核对版本。产品构建和下游导入仍在各自干净的工作区执行。

发布作业使用 `actions: read` 权限，从已核对的运行下载选定的 ZIP。创建草稿前，先核对 ZIP 的 SHA-256、源码提交、运行 ID 和尝试编号，全程不执行缓存内的程序。ZIP 和 Lake 归档在 Actions 中各自从上传时起暂存七天。

~~~bash
gh workflow run release.yml --repo the-omega-institute/omegamath --ref dev \
  -f tag=v0.2.1-rc.1 -f source="$SOURCE" \
  -f ci_run="$CI_RUN" -f ci_attempt="$CI_ATTEMPT"
~~~

通过 Actions 完成通知查看运行结果。在下游 Linux arm64 CI 和 macOS arm64 上使用同一源码和归档摘要验证已发布的候选版。验收通过后，确认 `main` 指向候选版标签对应的提交，再从 `main` 触发正式发布，沿用同一源码和 CI 尝试编号。

~~~bash
RC=v0.2.1-rc.1
gh workflow run release.yml --repo the-omega-institute/omegamath --ref main \
  -f tag=v0.2.1 -f candidate="$RC" -f source="$SOURCE" \
  -f ci_run="$CI_RUN" -f ci_attempt="$CI_ATTEMPT"
~~~

正式发布作业核对原始检查，从候选版下载全部三个文件，校验后按原字节发布。此时暂存的 Actions 产物可以已经过期。两种发布流程都先上传到草稿，核对 GitHub 的产物摘要，再读回已发布的标签所指提交和产物。重试时可以继续使用匹配的草稿。对于已经发布的标签和产物，工作流会核对其是否与预期发布内容一致。

[OmegaMath 首页](../README.zh-CN.md) · [发布文件与职责](../.chrono-harness/release-files.zh-CN.md)

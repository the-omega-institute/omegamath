# OmegaMath 发布指南

[English](release.md) | **简体中文**

使用完整的 Git 提交哈希固定 OmegaMath 源码，使用 SHA-256 摘要固定 Lake 归档。两项都记录在发布页的 `omegamath-release.json` 文件里。请使用同一份清单指定的工具链。根目录的 Lake 依赖锁中没有外部包。

从 v0.2.1 开始，每次发布只提供一份 Lake 归档 `omegamath-aarch64-unknown-linux-gnu.tar.gz`。Linux arm64 CI 使用固定的 Lean 工具链离线构建。归档包含编译后的 Lean 模块、生成的 C 源码和 Linux 原生可执行程序 `omegaBackendPlan`。Linux arm64 和 macOS arm64 用户共用这份归档。独立的 `checks/mathlib` 工作区使用 Mathlib 核对接口。[查看 OmegaMath 发布版本](https://github.com/the-omega-institute/omegamath/releases)

## 下游安装

将下游 Lake 配置中的 Git 版本设为发布清单的 `source` 字段值，使用相同的 Lean 工具链。切换固定版本时运行 `lake update`，并提交下游的依赖锁文件。

~~~toml
[[require]]
name = "omegamath"
git = "https://github.com/the-omega-institute/omegamath"
rev = "FULL_OMEGAMATH_SOURCE_SHA"
~~~

Lake 默认使用检出的源码。要复用已发布的构建产物，请下载所选标签对应的归档，按下游固定的 SHA-256 核对内容，再安装到全新的包构建目录中。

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
case "$(uname -s)-$(uname -m)" in
  Linux-aarch64) tar -xzf "$download/$archive" -C "$build" ;;
  Darwin-arm64) tar -xzf "$download/$archive" -C "$build" --exclude '*.c.o*' ./lib/lean ./ir ;;
  *) echo "Expected Linux arm64 or macOS arm64" >&2; exit 1 ;;
esac

lake --no-cache --no-build build \
  @omegamath/OmegaInit @omegamath/OmegaMathlib @omegamath/OmegaMath @omegamath/OmegaBuild
lake --no-cache build @omegamath/omegaBackendPlan
~~~

摘要取清单中 `sha256:` 后面的 64 个十六进制字符。在 Linux arm64 上，Lake 复用归档内的可执行程序。在 macOS arm64 上，Lake 使用归档中的 C 源码编译规划器的原生目标文件，链接成本机可执行程序。两个平台都可以直接导入归档中的 Lean 模块。

## 发布流程

基础版本取自 `lakefile.toml`。候选版标签为 `vVERSION-rc.N`，其中 `N` 是正整数。每个候选版使用新编号。正式版标签为 `vVERSION`。

确认目标提交已合入 `dev`，且该提交的 `check.yml` 中的 `Run full Omega check` 步骤成功，再触发 `release.yml`。可以使用成功的 `dev` 推送运行。如果推送时只检查了受影响的范围，请在 `dev` 上为同一提交手动触发 `check.yml` 并等待完成。提供完整的源码提交哈希、成功的完整检查运行 ID 和尝试编号。

发布检查使用触发时指定的工作流版本。即使完整检查后 `dev` 已前移，候选版仍取指定源码中的版本和工具链。工作流核对源码、运行和尝试编号，再检出该源码，在 `ubuntu-24.04-arm` 上构建归档。运行器在干净的工作区中断网构建，确认根依赖锁没有外部包。它将归档解压到新的下游工作区，导入每个编译好的模块并运行解压出的规划器。

~~~bash
gh workflow run release.yml --repo the-omega-institute/omegamath --ref dev \
  -f tag=v0.2.1-rc.1 -f source="$SOURCE" \
  -f ci_run="$CI_RUN" -f ci_attempt="$CI_ATTEMPT"
~~~

通过 Actions 完成通知查看运行结果。在下游 Linux arm64 CI 和 macOS arm64 上使用同一源码和归档摘要验证已发布的候选版。验收通过后，从候选版标签触发正式发布，沿用同一源码和 CI 尝试编号。

~~~bash
RC=v0.2.1-rc.1
gh workflow run release.yml --repo the-omega-institute/omegamath --ref "$RC" \
  -f tag=v0.2.1 -f candidate="$RC" -f source="$SOURCE" \
  -f ci_run="$CI_RUN" -f ci_attempt="$CI_ATTEMPT"
~~~

正式发布作业下载并校验候选版的全部产物，包括清单，按原字节发布。两种发布流程都先上传到草稿，核对 GitHub 的产物摘要，再读回已发布的标签所指提交和产物。重试时可以继续使用匹配的草稿。候选版发布作业可在七天内重用原始 Actions 产物。对于已经发布的标签和产物，工作流会核对其是否与预期发布内容一致。

[OmegaMath 首页](../README.zh-CN.md) · [发布文件与职责](../.chrono-harness/release-files.zh-CN.md)

# OmegaMath

[English](README.md) | **简体中文**

OmegaMath 是一个只依赖 Lean 4.35.0 工具链的数学库。发布包包含 `OmegaInit`、`OmegaMathlib` 和 `OmegaMath`。CI 在独立的 Lake 工作区中用固定版本的 Mathlib 对照公开接口，并用严格基础重放证明。[工具链](lean-toolchain) · [产品依赖锁](lake-manifest.json) · [对照工作区](checks/mathlib/lakefile.toml)

## 构建和导入

安装指定版本的 Lean 后，从仓库根目录构建。

```sh
lake build
```

Lean 文件可直接导入所需模块。例如下面的证明使用 OmegaMath 的自然数乘法定理。

```lean
prelude
import OmegaMath.Data.Nat

example (a k : Omega.Nat) :
    Omega.Eq ((a.mul k).mul (a.mul k)) ((a.mul a).mul (k.mul k)) :=
  Omega.Nat.square_mul a k
```

`src/OmegaMath/` 保存可以在纯 Lean 工具链上使用的数学。`OmegaInit` 提供 Lean Init 接口，`OmegaMathlib` 提供已独立实现的 Mathlib 子集。需要 Mathlib 的宿主证明位于 trureturing 的 `D5.*`。维护者可在独立工作区运行 Mathlib 对照。

## 使用指南

- [发布与下游安装](docs/release.zh-CN.md)介绍如何固定版本、校验归档并在下游项目中使用。
- [架构与验证](src/README.zh-CN.md)介绍六卷数学、后端选择和内核审计。
- [移植指南](skills/omega-math-migration/SKILL.zh-CN.md)介绍如何移植 Lean Init 或 Mathlib 声明并验证对应关系。
- [维护者指南](.chrono-harness/USAGE.zh-CN.md)介绍如何配置仓库工具和查看 PR 检查。

## 来源与许可

本库从 The Omega Institute 的 trureturing 项目提取，迁移基线为 `f0efd769822c578f4467c2a9e7e590e2ea219d8d`。源码保留原版权声明并使用 Apache License 2.0。[原始源码](https://github.com/the-omega-institute/trureturing/tree/f0efd769822c578f4467c2a9e7e590e2ea219d8d/src) · [许可](LICENSE)

# OmegaMath

OmegaMath 是一个 Lean 4 数学库。同一份项目数学源码可以使用官方 Lean Init 和 Mathlib 编译，也可以使用本库的严格基础核验。官方工具链与 Mathlib 固定为 v4.35.0。该库可以在独立检出中构建。[工具链](lean-toolchain) · [依赖锁](lake-manifest.json)

## 构建和导入

在安装了 elan 的机器上，从仓库根目录运行以下命令。第一条取回固定版本的 Mathlib 编译缓存，第二条构建本库。

```sh
lake exe cache get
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

`src/OmegaMath/` 保存项目数学。`src/OmegaInit/` 和 `src/OmegaMathlib/` 把公共接口连接到固定版本的官方实现。`strict/` 保存用于交叉核验的严格实现。后端选择、对应证明以及定向检查的示例见[架构与验证说明](src/README.md)。

## 来源与许可

本库从 The Omega Institute 的 trureturing 项目提取，迁移基线为 `f0efd769822c578f4467c2a9e7e590e2ea219d8d`。源码保留原版权声明并使用 Apache License 2.0。[原始源码](https://github.com/the-omega-institute/trureturing/tree/f0efd769822c578f4467c2a9e7e590e2ea219d8d/src) · [许可](LICENSE)

# 严格后端的 Omega 数学移植指南

[English](SKILL.md) | **简体中文**

先阅读[数学库指南](../../src/README.zh-CN.md)，了解固定的工具链版本、库的边界和已登记的检查。修改接口前，固定源码基线，确认涉及的声明、假设、定义和实际使用方。

1. 用固定版本的 Lean 工具链和根包的空依赖锁构建公开的 Omega 数学库。导入 Mathlib 或依赖这些证明的内容放在使用方项目的 D5 模块里。需要官方后端的 D5 模块可导入 `OmegaBuild.Commands`，在所有导入语句后写入 `compile_only_with_mathlib`。CI 在 `checks/mathlib/` 中用固定版本的参考实现核对共享数学代码。
2. 复用已验证的移植。严格版 Init 和 Mathlib 分别放在 `strict/OmegaInit/` 和 `strict/OmegaMathlib/`。严格源码使用 `module` 和 `prelude`。保留定义模块，在上游声明名前加 `Omega.`。公开的 `src/OmegaInit/` 为 Lean Init 提供别名，因此 `Omega.Nat` 就是 Lean 的 `Nat`。在 `src/OmegaMathlib/` 中用纯 Lean 实现公开的 Mathlib 子集，原创数学放在 `src/OmegaMath/`。修改严格版公开接口后，在仓库根目录运行 `mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- portable --regenerate-facades`，更新 Init 别名和 `checks/mathlib/src/OmegaMathlib/` 下的 Mathlib 参考模块。[Init 移植生成器](../../src/OmegaChecks/InitPort/README.zh-CN.md)按组检查官方声明的覆盖情况。
3. 对每项对应关系，找到固定版本中的确切声明，并在 Lean 中验证。运算逐点比较，谓词证明等价。更换载体时，写出并证明调用处使用的逆映射或像条件。将证明从稠密像推广时，检查延拓定理的前提。区分代表元相等与定理所证关系下的等价。对于原创构造，写明使用方要求的定律。
4. 同步更新受影响的实现和调用方。表示转换的适配代码与使用方放在一起。对应证明应保留原有量词、假设和结论，包括调用方使用的附加条件。
5. 对受影响的严格模块闭包运行 `lake test -- <strict-modules>`。对仓内受影响的消费模块运行 `mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- portable --backend both <consumer-modules>`，比较严格后端与 Mathlib 参考后端。检查报告中各后端排除的模块，并核对两端都能构建的模块编译后的导出比较结果。报告声明名、测试的根模块、对应证明和剩余缺口。引用历史测量时注明来源提交、声明、后端和比较范围。[移植来源与冻结证据](../../src/README.zh-CN.md#移植来源与冻结证据)

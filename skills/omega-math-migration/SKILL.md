---
name: omega-math-migration
description: Port Lean Init or Mathlib declarations and existing Lean formalizations to Omega Math, preserve the consumer's mathematical contract, and verify correspondence on the official and strict backends.
---

# Strict Omega Math migration

**English** | [简体中文](SKILL.zh-CN.md)

Read the [library guide](../../src/README.md) for the pinned toolchain, library boundaries, and registered checks. Fix the source baseline and identify the declarations, hypotheses, definitions, and actual consumers before changing their interfaces.

1. Build public Omega mathematics with the pinned Lean toolchain and the root package's empty dependency lock. Put proofs that import Mathlib or depend on such proofs in the consuming project's D5 modules. A D5 module that requires the official backend can import `OmegaBuild.Commands` and place `compile_only_with_mathlib` after its imports. CI compares shared mathematics with the pinned reference in `checks/mathlib/`.
2. Reuse checked ports. Put strict Init and Mathlib ports under `strict/OmegaInit/` and `strict/OmegaMathlib/`. Use `module` and `prelude` for strict code. Preserve the defining module and prepend `Omega.` to upstream declaration names. The public `src/OmegaInit/` aliases Lean Init, so `Omega.Nat` is Lean’s `Nat`. Implement the public Mathlib subset in pure Lean under `src/OmegaMathlib/` and put original mathematics under `src/OmegaMath/`. After changing a strict public interface, run `python3 src/OmegaChecks/portable.py --regenerate-facades` from the repository root to refresh the Init aliases and the Mathlib reference modules in `checks/mathlib/src/OmegaMathlib/`. The Init port generator checks coverage for groups of official declarations. [Init port generator](../../src/OmegaChecks/InitPort/README.md)
3. Identify the exact pinned declaration for each claimed counterpart and check the correspondence in Lean. Compare operations pointwise and predicates by equivalence. For carrier changes, state and prove the inverse or image condition used at the call site. When a proof extends from a dense image, check the extension theorem's hypotheses. Distinguish an equality of representatives from equality up to the relation that the actual theorem proves. For an original construction, specify the laws required by its consumer.
4. Update the affected owners and their callers. Keep adapters for representation changes with their consumers. Preserve the original quantifiers, hypotheses and conclusion in correspondence proofs, including the side conditions a caller uses.
5. Run `lake test -- <strict-modules>` for the affected strict closure. Run `python3 src/OmegaChecks/portable.py --backend both <consumer-modules>` for affected in-repository consumers to compare the strict and Mathlib reference backends. Check the reported backend exclusions and the compiled export comparison for modules that build on both backends. Report the declaration names, tested roots, correspondence proofs and any remaining gaps. Cite historical measurements with their originating commit, declaration, backend, and comparison scope. [Evidence provenance](../../src/README.md#port-origins-and-frozen-evidence)

---
name: omega-math-migration
description: Port Lean Init or Mathlib declarations and existing Lean formalizations to Omega Math, preserve the consumer's mathematical contract, and verify correspondence on the official and strict backends.
---

# Strict Omega Math migration

Read the [library guide](../../src/README.md) for the pinned toolchain, library boundaries, and registered checks. Fix the source baseline and identify the declarations, hypotheses, definitions, and actual consumers before changing their interfaces.

1. Choose the backend with the consumer. Ordinary publication uses pinned Lean and Mathlib. A module that requires the full Mathlib interface can import `OmegaBuild.Commands` and place `compile_only_with_mathlib` after its imports. Its importers inherit that choice. Consumers using the common interface can compile on both backends.
2. Reuse checked ports. Place an Init port under `strict/OmegaInit/`, a Mathlib port under `strict/OmegaMathlib/`, and original mathematics under `src/OmegaMath/`. Use `module` and `prelude` for strict code. For a standard-library port, preserve the defining module and prepend `Omega.` to the upstream declaration name. Regenerate official aliases with `python3 src/OmegaChecks/portable.py --regenerate-facades` after changing the strict public surface. Use the [Init port generator](../../src/OmegaChecks/InitPort/README.md) when checking coverage for a group of official Init declarations.
3. Identify the exact pinned declaration for each claimed counterpart and check the correspondence in Lean. Compare operations pointwise and predicates by equivalence. For carrier changes, state and prove the inverse or image condition used at the call site. When a proof extends from a dense image, check the extension theorem's hypotheses. Distinguish an equality of representatives from equality up to the relation that the actual theorem proves. For an original construction, specify the laws required by its consumer.
4. Update the affected owners and their callers. Keep adapters for representation changes with their consumers. Preserve the original quantifiers, hypotheses and conclusion in correspondence proofs, including the side conditions a caller uses.
5. Run `lake test -- <strict-modules>` for the affected strict closure. Run `python3 src/OmegaChecks/portable.py --backend both <consumer-modules>` for affected consumers. Check the reported backend exclusions and the compiled export comparison for modules that build on both backends. Report the declaration names, tested roots, correspondence proofs and any remaining gaps. Cite historical measurements with their originating commit, declaration, backend, and comparison scope. [Evidence provenance](../../src/README.md#移植来源与冻结证据)

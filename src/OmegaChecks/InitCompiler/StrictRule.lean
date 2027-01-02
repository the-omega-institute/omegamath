module
prelude
public import Init.Meta.Defs

/-!
# Strict rules for notation that Lean's `Init` also defines

The strict library reads `∃`, `[a, b]`, `xs[i]` and other notation as its own declarations. The same
compiled rules are used when the library is imported next to Lean's `Init`. Lean tries the newest
rule first. So without the test below, these rules would change the meaning of Lean's notation in
every file that imports the library.
-/

open Lean
namespace OmegaChecks.InitCompiler.StrictRule

/-- A declaration that is present exactly in the files that load Lean's `Init` as a whole, as every
file without `prelude` does. The projected library imports some modules of `Init`. Its projection
refuses the module of this declaration. -/
public meta def hostMarker : Name := `List.mergeSort_perm

/-- Use a strict rule only in files without Lean's whole `Init`. Otherwise Lean's own rule applies. -/
public meta def strictly (rule : Macro) : Macro := fun stx => do
  if ← Macro.hasDecl hostMarker then Macro.throwUnsupported else rule stx

end OmegaChecks.InitCompiler.StrictRule

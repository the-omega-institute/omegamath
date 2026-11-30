module
prelude
public import Init.Meta.Defs
import all Init.Data.Array.Perm

/-! Scoped infix syntax for the strict array permutation relation. -/

open Lean
namespace OmegaChecks.InitCompiler.ArrayPermSyntax

private meta def infixPerm (kind : Name) : TrailingParserDescr :=
  .trailingNode kind 50 50 (.binary `andthen (.symbol " ~ ") (.cat `term 51))

example : infixPerm `Array.«term_~_» = Array.«term_~_» := rfl

public meta def permutation := infixPerm `Omega.Array.«term_~_»

public meta def expand : Macro := fun stx => do
  let rel : Ident := ⟨.ident stx.getHeadInfo "Omega.Array.Perm".toRawSubstring
    `Omega.Array.Perm [.decl `Omega.Array.Perm []]⟩
  let lhs : TSyntax `term := ⟨stx[0]⟩
  let rhs : TSyntax `term := ⟨stx[2]⟩
  `($rel $lhs $rhs)

/-- The formatter resolves a syntax node by its executable Lean parser descriptor.
The public translated descriptor keeps its independent Omega carrier. -/
public meta def printed := infixPerm `OmegaChecks.InitCompiler.ArrayPermSyntax.printed

public meta def unexpand : PrettyPrinter.Unexpander
  | `($f:ident $lhs:term $rhs:term) => withRef f do
    let info ← MonadRef.mkInfoFromRefPos
    return .node3 info `OmegaChecks.InitCompiler.ArrayPermSyntax.printed lhs.raw (.atom info " ~ ") rhs.raw
  | _ => throw ()

end OmegaChecks.InitCompiler.ArrayPermSyntax

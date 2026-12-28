module
prelude
public import Init.Meta.Defs
import all Init.Data.Array.Perm
import all Init.Data.Vector.Perm

/-! Scoped infix syntax for the strict array permutation relation. -/

open Lean
namespace OmegaChecks.InitCompiler.ArrayPermSyntax

private meta def infixPerm (kind : Name) : TrailingParserDescr :=
  .trailingNode kind 50 50 (.binary `andthen (.symbol " ~ ") (.cat `term 51))

example : infixPerm `Array.«term_~_» = Array.«term_~_» := rfl

public meta def permutation := infixPerm `Omega.Array.«term_~_»

example : infixPerm `Vector.«term_~_» = Vector.«term_~_» := rfl

public meta def vectorPermutation := infixPerm `Omega.Vector.«term_~_»

private meta def expandPerm (name : Name) (spelling : String) : Macro := fun stx => do
  let rel : Ident := ⟨.ident stx.getHeadInfo spelling.toRawSubstring name [.decl name []]⟩
  let lhs : TSyntax `term := ⟨stx[0]⟩
  let rhs : TSyntax `term := ⟨stx[2]⟩
  `($rel $lhs $rhs)

public meta def expand := expandPerm `Omega.Array.Perm "Omega.Array.Perm"

public meta def vectorExpand := expandPerm `Omega.Vector.Perm "Omega.Vector.Perm"

/-- The formatter resolves a syntax node by its executable Lean parser descriptor.
The public translated descriptor keeps its independent Omega carrier. -/
public meta def printed := infixPerm `OmegaChecks.InitCompiler.ArrayPermSyntax.printed

public meta def vectorPrinted := infixPerm `OmegaChecks.InitCompiler.ArrayPermSyntax.vectorPrinted

private meta def unexpandPerm (kind : Name) : PrettyPrinter.Unexpander
  | `($f:ident $lhs:term $rhs:term) => withRef f do
    let info ← MonadRef.mkInfoFromRefPos
    return .node3 info kind lhs.raw (.atom info " ~ ") rhs.raw
  | _ => throw ()

public meta def unexpand := unexpandPerm `OmegaChecks.InitCompiler.ArrayPermSyntax.printed

public meta def vectorUnexpand := unexpandPerm `OmegaChecks.InitCompiler.ArrayPermSyntax.vectorPrinted

end OmegaChecks.InitCompiler.ArrayPermSyntax

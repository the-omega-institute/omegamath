module
prelude
public import Init.Meta.Defs
public meta import Lean.Data.Name
public meta import Init.Data.Array.Mem
import all Init.Data.Array.Mem
import all Init.WFTactics
public meta import OmegaChecks.InitCompiler.StrictRule

/-! Executable well-founded recursion tactics over the strict data types. -/

open Lean
namespace OmegaChecks.InitCompiler.TerminationSyntax
open StrictRule (strictly)

private meta def mathName (n : Name) : Name :=
  if [`invImage, `InvImage, `Prod.lex, `sizeOfWFRel, `measure, `Nat.lt_wfRel,
      `WellFoundedRelation.rel, `sizeOf_nat, `Nat.sub_succ_lt_self, `Nat.pred_lt_of_lt,
      `Nat.pred_lt, `Prod.Lex.right, `Prod.Lex.left, `PSigma.Lex.right, `PSigma.Lex.left,
      `Nat.lt_of_lt_of_le, `Array.sizeOf_get, `Array.sizeOf_getElem, `Array.sizeOf_lt_of_mem].contains n then
    `Omega ++ n
  else n

private meta def resolve : Syntax.Preresolved → Syntax.Preresolved
  | .decl n fields => .decl (mathName n) fields
  | .namespace n => .namespace n

mutual
private meta def resolveSyntax : Syntax → Syntax
  | .missing => .missing
  | .atom i s => .atom i s
  | .ident i raw n rs => .ident i raw (mathName n) (rs.map resolve)
  | .node i k args => .node i k (resolveArgs args)
private meta def resolveArgs : Array Syntax → Array Syntax
  | .mk args => .mk (resolveChildren args)
private meta def resolveChildren : List Syntax → List Syntax
  | [] => []
  | a :: as => resolveSyntax a :: resolveChildren as
end

private meta def adapt (pinned : Macro) : Macro := strictly fun input => do
  return resolveSyntax (← pinned input)

public meta def simpWF : Macro := adapt _root_._aux_Init_WFTactics___macroRules_tacticSimp_wf_1

public meta def cleanWF : Macro := adapt _root_._aux_Init_WFTactics___macroRules_tacticClean_wf_1

public meta def beforeOmegaSub : Macro := adapt _root_._aux_Init_WFTactics___macroRules_tacticDecreasing_trivial_pre_omega_1

public meta def beforeOmegaPredBound : Macro := adapt _root_._aux_Init_WFTactics___macroRules_tacticDecreasing_trivial_pre_omega_2

public meta def beforeOmegaPred : Macro := adapt _root_._aux_Init_WFTactics___macroRules_tacticDecreasing_trivial_pre_omega_3

public meta def decreasingWith : Macro := adapt _root_._aux_Init_WFTactics___macroRules_tacticDecreasing_with__1

/-- The strict array index bound has a direct size proof even when arithmetic simp runs on host naturals. -/
public meta def arrayGet : Macro := fun input => do
  let pinned ← adapt _root_.Array._aux_Init_Data_Array_Mem___macroRules_Array_tacticArray_get_dec_1 input
  let name := `Omega.Array.sizeOf_getElem
  let bound : Ident := ⟨.ident .none "Omega.Array.sizeOf_getElem".toRawSubstring name [.decl name []]⟩
  `(tactic| first | (apply $bound; done) | $(⟨pinned⟩):tactic)

public meta def arrayMem : Macro := adapt _root_.Array._aux_Init_Data_Array_Mem___macroRules_Array_tacticArray_mem_dec_1

public meta def tryArraySteps : Macro := strictly fun _ =>
  `(tactic| first | (array_mem_dec; done) | (array_get_dec; done))

end OmegaChecks.InitCompiler.TerminationSyntax

module
prelude
public import Init.Meta.Defs
public meta import Lean.Data.Name
public meta import Init.Data.Range.Polymorphic.GetElemTactic
import all Init.Data.Range.Polymorphic.Basic
import all Init.Data.Range.Basic
import all Init.Data.Range.Polymorphic.GetElemTactic
public meta import OmegaChecks.InitCompiler.StrictRule

/-! The legacy range grammar and its positive-step constructors for strict naturals. -/

open Lean
namespace OmegaChecks.InitCompiler.RangeSyntax
open StrictRule (strictly)

private meta def term := ParserDescr.cat `term 0
private meta def colon := ParserDescr.symbol ":"
private meta def seq := ParserDescr.binary `andthen
private meta def limit (bounds : ParserDescr) := seq (seq bounds colon) term
private meta def range (kind : Name) (bounds : ParserDescr) : ParserDescr :=
  .node kind 1024 (seq (seq (.symbol "[") (.unary `withoutPosition bounds)) (.symbol "]"))

public meta def untilIndex := range `Omega.Std.Legacy.Range.«term[:_]» (seq colon term)
public meta def between := range `Omega.Std.Legacy.Range.«term[_:_]» (limit term)
public meta def untilStep := range `Omega.Std.Legacy.Range.«term[:_:_]» (limit (seq colon term))
public meta def betweenStep := range `Omega.Std.Legacy.Range.«term[_:_:_]» (limit (limit term))

private meta def withKind (kind : Name) : ParserDescr → ParserDescr
  | .node _ prec parser => .node kind prec parser
  | other => other

example : withKind `Std.Legacy.Range.«term[:_]» untilIndex = Std.Legacy.Range.«term[:_]» := rfl
example : withKind `Std.Legacy.Range.«term[_:_]» between = Std.Legacy.Range.«term[_:_]» := rfl
example : withKind `Std.Legacy.Range.«term[:_:_]» untilStep = Std.Legacy.Range.«term[:_:_]» := rfl
example : withKind `Std.Legacy.Range.«term[_:_:_]» betweenStep = Std.Legacy.Range.«term[_:_:_]» := rfl

private meta def callee (spelling : String) (name : Name) : Ident :=
  ⟨.ident .none spelling.toRawSubstring name [.decl name []]⟩

private meta def ctor := callee "Omega.Std.Legacy.Range.mk" `Omega.Std.Legacy.Range.mk
private meta def decideTrue := callee "Omega.of_decide_eq_true" `Omega.of_decide_eq_true
private meta def refl := callee "rfl" `rfl

private meta def arg (stx : Syntax) (i : Nat) : TSyntax `term := ⟨stx[i]⟩

public meta def expandUntil : Macro := strictly fun stx => `($ctor 0 $(arg stx 2) 1 (by exact $decideTrue $refl))
public meta def expandBetween : Macro := strictly fun stx => `($ctor $(arg stx 1) $(arg stx 3) 1 (by exact $decideTrue $refl))
public meta def expandUntilStep : Macro := strictly fun stx =>
  `($ctor 0 $(arg stx 2) $(arg stx 4) (by exact $decideTrue $refl))
public meta def expandBetweenStep : Macro := strictly fun stx =>
  `($ctor $(arg stx 1) $(arg stx 3) $(arg stx 5) (by exact $decideTrue $refl))

public meta def expandIndexBound : Macro := strictly fun _ => do
  let helper := callee "Omega.Membership.get_elem_helper" `Omega.Membership.get_elem_helper
  `(tactic| (apply $helper; assumption; exact $refl))

private meta def rangeName (name : Name) :=
  if Name.isPrefixOf `Vector.size name || Name.isPrefixOf `Array name || Name.isPrefixOf `Std name then `Omega ++ name
  else name

private meta def translateResolutions : List Syntax.Preresolved → List Syntax.Preresolved := List.map fun
  | Syntax.Preresolved.decl n fields => .decl (rangeName n) fields
  | .namespace ns => .namespace (rangeName ns)

mutual
private meta def translateRangeSyntax : Syntax → Syntax
  | .missing => .missing
  | .atom i val => .atom i val
  | .node i k a => .node i k (translateArgs a)
  | .ident i r n rs => .ident i r (rangeName n) (translateResolutions rs)
private meta def translateArgs : Array Syntax → Array Syntax
  | .mk args => .mk (translateChildren args)
private meta def translateChildren : List Syntax → List Syntax
  | [] => []
  | x :: xs => translateRangeSyntax x :: translateChildren xs
end

/-- Apply the pinned exact-bound rule using the strict lifted range lemmas. -/
public meta def expandBasicRangeIndex : Macro := strictly fun stx => do
  let expansion ← Std._aux_Init_Data_Range_Polymorphic_Basic___macroRules_tacticGet_elem_tactic_extensible_1 stx
  return translateRangeSyntax expansion

set_option backward.match.sparseCases false in
/-- Try the pinned arithmetic branch and the exact upper-bound branches in one tactic choice. -/
private meta def withExactBounds (arithmetic basic : Syntax) : Syntax :=
  match arithmetic, basic with
  | .node i k ⟨head :: .node bi bk ⟨step :: _ :: []⟩ :: []⟩,
    .node _ _ ⟨_ :: .node _ _ exactBounds :: []⟩ =>
    .node i k ⟨[head, .node bi bk ⟨step :: exactBounds.toList⟩]⟩
  | _, _ => arithmetic

/-- Resolve both pinned index rules against the strict range and slice interfaces. -/
public meta def expandRangeIndex : Macro := strictly fun stx => do
  let expansion ← _root_._aux_Init_Data_Range_Polymorphic_GetElemTactic___macroRules_tacticGet_elem_tactic_extensible_1 stx
  return withExactBounds (translateRangeSyntax expansion) (← expandBasicRangeIndex stx)

end OmegaChecks.InitCompiler.RangeSyntax

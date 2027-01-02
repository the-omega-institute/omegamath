module
prelude
public import Init.Meta.Defs
public meta import Init.BinderPredicates
public meta import OmegaChecks.InitCompiler.StrictRule

/-! The pinned predicate grammar with elaboration against the strict relation classes. -/

open Lean
namespace OmegaChecks.InitCompiler.BinderSyntax
open StrictRule (strictly)

private meta def callee (name : Name) : Ident :=
  ⟨.ident .none "relation".toRawSubstring name [.decl name []]⟩

private meta def expandBinder (existential : Bool) : Macro := strictly fun stx => do
  let binder := stx[1][0]
  let x : Ident ← if binder.isIdent then pure (⟨binder⟩ : Ident) else do
    let fresh ← MonadQuotation.addMacroScope `x
    pure (⟨.ident .none "x".toRawSubstring fresh []⟩ : Ident)
  let test : Term := ⟨.node stx.getHeadInfo `Lean.«termSatisfies_binder_pred%__»
    #[mkAtom "satisfies_binder_pred%", x.raw, stx[2]]⟩
  let body : Term := ⟨stx[4]⟩
  if existential then
    let existsTerm := callee `Omega.Exists
    let andTerm := callee `Omega.And
    `($existsTerm fun $x:ident => $andTerm $test $body)
  else
    `(∀ $x:ident, $test → $body)

public meta def existential := expandBinder true
public meta def universal := expandBinder false

private meta def expandRelation (kind relation : Name) (reverse negated : Bool) : Macro := strictly fun stx => do
  let pred := stx[2]
  unless pred.getKind == kind do Macro.throwUnsupported
  let left : Term := ⟨stx[1]⟩
  let right : Term := ⟨pred[1]⟩
  let rel := callee relation
  let out ← if reverse then `($rel $right $left) else `($rel $left $right)
  if negated then
    let negate := callee `Not
    `($negate $out)
  else pure out

public meta def greater := expandRelation `Lean.«binderPred>_» `Omega.GT.gt false false
public meta def greaterEqual := expandRelation `Lean.«binderPred≥_» `Omega.GE.ge false false
public meta def less := expandRelation `Lean.«binderPred<_» `Omega.LT.lt false false
public meta def lessEqual := expandRelation `Lean.«binderPred≤_» `Omega.LE.le false false
public meta def different := expandRelation `Lean.«binderPred≠_» `Omega.Ne false false
public meta def member := expandRelation `Lean.«binderPred∈_» `Omega.Membership.mem true false
public meta def nonmember := expandRelation `Lean.«binderPred∉_» `Omega.Membership.mem true true
public meta def subset := expandRelation `Lean.«binderPred⊆_» `Omega.HasSubset.Subset false false
public meta def strictSubset := expandRelation `Lean.«binderPred⊂_» `Omega.HasSSubset.SSubset false false
public meta def superset := expandRelation `Lean.«binderPred⊇_» `Omega.HasSubset.Subset true false
public meta def strictSuperset := expandRelation `Lean.«binderPred⊃_» `Omega.HasSSubset.SSubset true false

end OmegaChecks.InitCompiler.BinderSyntax

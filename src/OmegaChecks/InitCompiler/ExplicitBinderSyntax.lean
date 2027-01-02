module
prelude
public meta import Init.Meta.Defs
public meta import Init.GetElem
public meta import OmegaChecks.InitCompiler.StrictRule

open Lean

namespace OmegaChecks.InitCompiler.ExplicitBinderSyntax
open StrictRule (strictly)

private meta def bindNames (callee : Ident) (type? : Option Term) (body : Term) :
    List Syntax → MacroM Term
  | [] => pure body
  | name :: rest => do
    let inner ← bindNames callee type? body rest
    let stx := name[0]
    let binder : Ident := ⟨stx⟩
    match stx.isIdent, type? with
    | true, some ty => `($callee fun $binder : $ty => $inner)
    | true, none => `($callee fun $binder => $inner)
    | false, some ty => `($callee fun _ : $ty => $inner)
    | false, none => `($callee fun _ => $inner)

private meta def bindGroups (callee : Ident) (body : Term) : List Syntax → MacroM Term
  | [] => pure body
  | group :: rest => do
    unless group.getKind == `Lean.bracketedExplicitBinders do Macro.throwUnsupported
    bindNames callee (some ⟨group[3]⟩) (← bindGroups callee body rest) group[1].getArgs.toList

private meta def expand (name : Name) (product : Bool) : Macro := strictly fun stx => do
  let callee : Ident := ⟨.ident stx.getHeadInfo "binder".toRawSubstring name [.decl name []]⟩
  if product then
    bindGroups callee ⟨stx[2]⟩ [stx[0]]
  else
    let binders := stx[1][0]
    let body := (⟨stx[3]⟩ : Term)
    if binders.getKind == `Lean.unbracketedExplicitBinders then
      let type? := match binders[1].getArgs.toList with
        | [] => none
        | _ :: _ => some (⟨binders[1][1]⟩ : Term)
      bindNames callee type? body binders[0].getArgs.toList
    else
      bindGroups callee body binders.getArgs.toList

public meta def existential := expand `Omega.Exists false
public meta def sigma := expand `Omega.Sigma false
public meta def psigma := expand `Omega.PSigma false
public meta def product := expand `Omega.Sigma true
public meta def pproduct := expand `Omega.PSigma true

end OmegaChecks.InitCompiler.ExplicitBinderSyntax

module
prelude
public meta import Init.GetElem
public meta import Init.NotationExtra
public meta import OmegaChecks.InitCompiler.StrictRule

open Lean

namespace OmegaChecks.InitCompiler.OperatorSyntax
open StrictRule (strictly)

private meta def callee (spelling : String) (name : Name) : Ident :=
  ⟨.ident .none spelling.toRawSubstring name [.decl name []]⟩

private meta def expandIndex : Macro
  | `($xs[$i]) => do
    let get := callee "Omega.GetElem.getElem" `Omega.GetElem.getElem
    `($get:ident $xs $i (by get_elem_tactic))
  | `($xs[$i]'$h) => do
    let get := callee "Omega.GetElem.getElem" `Omega.GetElem.getElem
    `($get:ident $xs $i $h)
  | `($xs[$i]?) => do
    let get := callee "Omega.GetElem?.getElem?" `Omega.GetElem?.getElem?
    `($get:ident $xs $i)
  | `($xs[$i]!) => do
    let get := callee "Omega.GetElem?.getElem!" `Omega.GetElem?.getElem!
    `($get:ident $xs $i)
  | _ => Macro.throwUnsupported

public meta def index : Macro := strictly expandIndex

public meta def finBound : Macro := strictly fun _ => do
  let lemmaName := callee "Omega.Fin.val_lt_of_le" `Omega.Fin.val_lt_of_le
  `(tactic| (with_reducible apply $lemmaName); first | assumption | (get_elem_tactic_extensible; done))

private meta def infixApp (spelling : String) (name : Name) : Macro := strictly fun stx => do
  let op := callee spelling name
  let lhs : Term := ⟨stx[0]⟩
  let rhs : Term := ⟨stx[2]⟩
  `($op:ident $lhs $rhs)

public meta def mapRev := infixApp "Omega.Functor.mapRev" `Omega.Functor.mapRev
public meta def orM := infixApp "Omega.orM" `Omega.orM
public meta def andM := infixApp "Omega.andM" `Omega.andM
public meta def kleisliRight := infixApp "Omega.Bind.kleisliRight" `Omega.Bind.kleisliRight
public meta def kleisliLeft := infixApp "Omega.Bind.kleisliLeft" `Omega.Bind.kleisliLeft
public meta def bindLeft := infixApp "Omega.Bind.bindLeft" `Omega.Bind.bindLeft

end OmegaChecks.InitCompiler.OperatorSyntax

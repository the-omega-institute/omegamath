/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.RArray
import all OmegaInit.Data.Nat.Bitwise.Basic
import OmegaInit.Data.List.Basic

port_definition Nat.Internal.Linear.Var
port_definition Nat.Internal.Linear.Context
port_definition Nat.Internal.Linear.fixedVar with_native_code
port_definition Nat.Internal.Linear.Var.denote
port_structural_code Nat.Internal.Linear.Var.denote on_arg 2 using
  fun ctx v => Bool.casesOn (motive := fun _ => Nat) (Nat.beq v Omega.Nat.Internal.Linear.fixedVar)
    (Omega.Lean.RArray.get ctx v) (Nat.succ Nat.zero)
port_definition Nat.Internal.Linear.Poly
port_definition Nat.Internal.Linear.hugeFuel with_native_code
port_inductive Nat.Internal.Linear.Expr
port_constructor_eliminators Nat.Internal.Linear.Expr
port_definition Nat.Internal.Linear.Expr.below
port_definition Nat.Internal.Linear.Expr.brecOn.go
port_definition Nat.Internal.Linear.Expr.brecOn
port_definition Nat.Internal.Linear.Expr.denote.match_1
port_definition Nat.Internal.Linear.Expr.denote._f
port_definition Nat.Internal.Linear.Expr.denote
open Omega.Nat.Internal.Linear in
port_structural_code Nat.Internal.Linear.Expr.denote on_arg 2 using
  fun ctx e => Expr.casesOn (motive := fun _ => Nat) e
    (fun n => n) (fun v => Var.denote ctx v)
    (fun a b => Nat.add (Expr.denote ctx a) (Expr.denote ctx b))
    (fun k a => Nat.mul k (Expr.denote ctx a))
    (fun a k => Nat.mul (Expr.denote ctx a) k)
port_definition Nat.Internal.Linear.Expr.inc with_native_code

port_definition Nat.Internal.Linear.Poly.denote.match_1
port_definition Nat.Internal.Linear.Poly.denote._f
port_definition Nat.Internal.Linear.Poly.denote
open Omega.Nat.Internal.Linear in
port_structural_code Nat.Internal.Linear.Poly.denote on_arg 2 using
  fun ctx p => Omega.List.casesOn (motive := fun _ => Nat) p Nat.zero
    (fun kv rest => Nat.add (Nat.mul kv.fst (Var.denote ctx kv.snd)) (Poly.denote ctx rest))
port_definition Nat.Internal.Linear.Poly.denote_eq
port_definition Nat.Internal.Linear.Poly.denote_le
port_definition Nat.Internal.Linear.Poly.isNum?._sparseCasesOn_1 by_constructive_casts
port_definition Nat.Internal.Linear.Poly.isZero.match_1 with_native_code
port_definition Nat.Internal.Linear.Poly.isZero with_native_code
port_proof Nat.Internal.Linear.Poly.isZero.eq_1 by_constructive_casts
namespace Omega.Nat.Internal.Linear

private theorem isZeroOfNeNil (p : Poly) (h : Eq p Omega.List.nil → Omega.False) :
    Eq (Poly.isZero p) Bool.false :=
  Omega.List.casesOn (motive := fun xs => (Eq xs Omega.List.nil → Omega.False) →
      Eq (Poly.isZero xs) Bool.false) p
    (fun impossible => Omega.False.elim (impossible rfl)) (fun _ _ _ => rfl) h

private theorem denoteZero (ctx : Context) {p : Poly} (h : Eq (Poly.isZero p) Bool.true) :
    Eq (Poly.denote ctx p) Nat.zero :=
  Omega.List.casesOn (motive := fun xs => Eq (Poly.isZero xs) Bool.true →
      Eq (Poly.denote ctx xs) Nat.zero) p
    (fun _ => rfl) (fun _ _ impossible => Bool.noConfusion impossible) h

end Omega.Nat.Internal.Linear

port_proof Nat.Internal.Linear.Poly.isZero.eq_2 using Omega.Nat.Internal.Linear.isZeroOfNeNil
port_proof Nat.Internal.Linear.Poly.of_isZero using Omega.Nat.Internal.Linear.denoteZero
port_proof Nat.Internal.Linear.Poly.denote_cons by_reflexivity
port_definition Nat.Internal.Linear.Poly.isNonZero._f
port_definition Nat.Internal.Linear.Poly.isNonZero
port_structural_code Nat.Internal.Linear.Poly.isNonZero on_arg 1
port_proof Nat.Internal.Linear.Poly.isNonZero.eq_1 by_reflexivity
port_proof Nat.Internal.Linear.Poly.isNonZero.eq_2 by_reflexivity

port_native_records Nat.Internal.Linear.PolyCnstr, Nat.Internal.Linear.ExprCnstr
port_definition Nat.Internal.Linear.PolyCnstr.isValid with_native_code
port_definition Nat.Internal.Linear.PolyCnstr.isUnsat with_native_code
port_definition Nat.Internal.Linear.PolyCnstr.denote
port_definition Nat.Internal.Linear.ExprCnstr.denote
port_proof Nat.Internal.Linear.PolyCnstr.isValid.eq_1 by_reflexivity
port_proof Nat.Internal.Linear.PolyCnstr.isUnsat.eq_1 by_reflexivity
port_definition Nat.Internal.elimOffset with_native_code

/- The following pinned public types use equality between propositions.
Poly.denote_eq_cancel_eq and Poly.denote_le_cancel_eq identify the predicates
before and after cancellation. Expr.of_cancel_eq, Expr.of_cancel_le,
Expr.of_cancel_lt, ExprCnstr.denote_toNormPoly and ExprCnstr.eq_of_toNormPoly_eq
transport those predicate identities across expression normalisation.
PolyCnstr.eq_true_of_isValid, PolyCnstr.eq_false_of_isUnsat,
ExprCnstr.eq_true_of_isValid and ExprCnstr.eq_false_of_isUnsat identify the
denotation with True or False. The necessary arithmetic identities are checked
in OmegaChecks.InitInventory.OrderedAlgebra.
The pinned proofs of Expr.num.injEq, Expr.var.injEq, Expr.add.injEq,
Expr.mulL.injEq, Expr.mulR.injEq, PolyCnstr.mk.injEq and ExprCnstr.mk.injEq
identify constructor and field equality propositions using propext. -/

/- Open constructor proposition equalities at their pinned types.
Nat.Internal.Linear.Expr.add.injEq, Nat.Internal.Linear.Expr.mulL.injEq,
Nat.Internal.Linear.Expr.mulR.injEq, Nat.Internal.Linear.Expr.num.injEq,
Nat.Internal.Linear.Expr.var.injEq, Nat.Internal.Linear.ExprCnstr.mk.injEq,
Nat.Internal.Linear.PolyCnstr.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/

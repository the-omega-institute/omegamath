/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Nat.Internal.Linear
import OmegaInit.Data.List.BasicAux
import all OmegaInit.Data.List.Basic
import OmegaInit.SizeOf
import OmegaInit.Data.Prod
import OmegaInit.Data.Bool

port_inductive Nat.Internal.SOM.Expr
port_constructor_eliminators Nat.Internal.SOM.Expr
port_definition Nat.Internal.SOM.Expr.below
port_definition Nat.Internal.SOM.Expr.brecOn.go
port_definition Nat.Internal.SOM.Expr.brecOn
port_definition Nat.Internal.SOM.Mon
port_definition Nat.Internal.SOM.Poly
port_definition Nat.Internal.SOM.instInhabitedExpr.default
port_definition Nat.Internal.SOM.instInhabitedExpr
port_definition Nat.Internal.SOM.Expr.denote.match_1
port_definition Nat.Internal.SOM.Expr.denote._f
port_definition Nat.Internal.SOM.Expr.denote
port_structural_code Nat.Internal.SOM.Expr.denote on_arg 2 using
  fun ctx e => Omega.Nat.Internal.SOM.Expr.casesOn (motive := fun _ => Nat) e
    (fun i => i) (fun v => Omega.Nat.Internal.Linear.Var.denote ctx v)
    (fun a b => Nat.add (Omega.Nat.Internal.SOM.Expr.denote ctx a) (Omega.Nat.Internal.SOM.Expr.denote ctx b))
    (fun a b => Nat.mul (Omega.Nat.Internal.SOM.Expr.denote ctx a) (Omega.Nat.Internal.SOM.Expr.denote ctx b))
port_definition Nat.Internal.SOM.Mon.denote.match_1
port_definition Nat.Internal.SOM.Mon.denote._f
port_definition Nat.Internal.SOM.Mon.denote
port_structural_code Nat.Internal.SOM.Mon.denote on_arg 2 using
  fun ctx m => Omega.List.casesOn (motive := fun _ => Nat) m (Nat.succ Nat.zero)
    (fun v tail => Nat.mul (Omega.Nat.Internal.Linear.Var.denote ctx v) (Omega.Nat.Internal.SOM.Mon.denote ctx tail))
port_definition Nat.Internal.SOM.Poly.denote.match_1
port_definition Nat.Internal.SOM.Poly.denote._f
port_definition Nat.Internal.SOM.Poly.denote
port_structural_code Nat.Internal.SOM.Poly.denote on_arg 2 using
  fun ctx p => Omega.List.casesOn (motive := fun _ => Nat) p Nat.zero
    (fun km rest => Nat.add (Nat.mul km.fst (Omega.Nat.Internal.SOM.Mon.denote ctx km.snd))
      (Omega.Nat.Internal.SOM.Poly.denote ctx rest))
port_private_declaration Nat.Internal.SOM.Mon.mul.go.match_3
port_private_declaration Nat.Internal.SOM.Mon.mul.go.match_1
port_private_declaration Nat.Internal.SOM.Mon.mul.go._f
port_structural_code private Nat.Internal.SOM.Mon.mul.go on_arg 1
namespace Omega.Nat.Internal.SOM

@[irreducible] public def Mon.mul (m₁ m₂ : Mon) : Mon :=
  Mon.mul.go Omega.Nat.Internal.Linear.hugeFuel m₁ m₂

end Omega.Nat.Internal.SOM
port_private_declaration Nat.Internal.SOM.Poly.add.go.match_1
port_private_declaration Nat.Internal.SOM.Poly.add.go._f
port_structural_code private Nat.Internal.SOM.Poly.add.go on_arg 1
namespace Omega.Nat.Internal.SOM

@[irreducible] public def Poly.add (p₁ p₂ : Poly) : Poly :=
  Poly.add.go Omega.Nat.Internal.Linear.hugeFuel p₁ p₂

end Omega.Nat.Internal.SOM
port_definition Nat.Internal.SOM.Poly.insertSorted._f
port_definition Nat.Internal.SOM.Poly.insertSorted
port_structural_code Nat.Internal.SOM.Poly.insertSorted on_arg 3
port_private_declaration Nat.Internal.SOM.Poly.mulMon.go._f
port_structural_code private Nat.Internal.SOM.Poly.mulMon.go on_arg 3
namespace Omega.Nat.Internal.SOM

@[irreducible] public def Poly.mulMon (p : Poly) (k : Nat) (m : Mon) : Poly :=
  Poly.mulMon.go k m p Omega.List.nil

end Omega.Nat.Internal.SOM
port_private_declaration Nat.Internal.SOM.Poly.mul.go._f
port_structural_code private Nat.Internal.SOM.Poly.mul.go on_arg 2
namespace Omega.Nat.Internal.SOM

@[irreducible] public def Poly.mul (p₁ p₂ : Poly) : Poly :=
  Poly.mul.go p₂ p₁ Omega.List.nil

end Omega.Nat.Internal.SOM
port_definition Nat.Internal.SOM.Expr.toPoly._f
port_definition Nat.Internal.SOM.Expr.toPoly
port_structural_code Nat.Internal.SOM.Expr.toPoly on_arg 1

port_definition Nat.Internal.SOM.Expr.noConfusionType
port_definition Nat.Internal.SOM.Expr.noConfusion
port_definition Nat.Internal.SOM.Expr.num.noConfusion
port_definition Nat.Internal.SOM.Expr.var.noConfusion
port_definition Nat.Internal.SOM.Expr.add.noConfusion
port_definition Nat.Internal.SOM.Expr.mul.noConfusion
port_definition Nat.Internal.SOM.Expr._sizeOf_1
port_definition Nat.Internal.SOM.Expr._sizeOf_inst
port_proof Nat.Internal.SOM.Expr.brecOn.eq by_constructive_casts
port_proof Nat.Internal.SOM.Expr.num.inj by_constructive_casts
port_proof Nat.Internal.SOM.Expr.var.inj by_constructive_casts
port_proof Nat.Internal.SOM.Expr.add.inj by_constructive_casts
port_proof Nat.Internal.SOM.Expr.mul.inj by_constructive_casts
port_proof Nat.Internal.SOM.Expr.num.sizeOf_spec by_constructive_casts
port_proof Nat.Internal.SOM.Expr.var.sizeOf_spec by_constructive_casts
port_proof Nat.Internal.SOM.Expr.add.sizeOf_spec by_constructive_casts
port_proof Nat.Internal.SOM.Expr.mul.sizeOf_spec by_constructive_casts
port_proof Nat.Internal.SOM.Mon.append_denote._f by_constructive_casts
port_proof Nat.Internal.SOM.Mon.append_denote by_constructive_casts
port_proof Nat.Internal.SOM.Poly.append_denote._f by_constructive_casts
port_proof Nat.Internal.SOM.Poly.append_denote by_constructive_casts

/- The pinned constructor equations Expr.num.injEq, Expr.var.injEq,
Expr.add.injEq and Expr.mul.injEq use propext to equate propositions. -/

/- Open constructor proposition equalities at their pinned types.
Nat.Internal.SOM.Expr.add.injEq, Nat.Internal.SOM.Expr.mul.injEq, Nat.Internal.SOM.Expr.num.injEq,
Nat.Internal.SOM.Expr.var.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/

port_private_declaration Nat.Internal.SOM.Mon.mul.go.match_1.splitter by_constructive_rules keeping_private_names
port_private_declaration Nat.Internal.SOM.Mon.mul.go.match_1.eq_2 by_constructive_rules keeping_private_names
port_private_declaration Nat.Internal.SOM.Mon.mul_denote.go by_constructive_rules keeping_private_names
port_proof Nat.Internal.SOM.Mon.mul_denote by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Nat.Internal.SOM.Poly.denote_insertSorted from OmegaChecks.InitPort.Alternatives.NatSOM by_constructive_rules keeping_private_names
port_private_declaration Nat.Internal.SOM.Poly.mulMon_denote.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration Nat.Internal.SOM.Poly.mulMon_denote.go._f by_constructive_rules keeping_private_names
port_private_declaration Nat.Internal.SOM.Poly.mulMon_denote.go by_constructive_rules keeping_private_names
port_proof Nat.Internal.SOM.Poly.mulMon_denote by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration Nat.Internal.SOM.Poly.add_denote.go keeping_private_names from OmegaChecks.InitPort.Alternatives.NatSOM
port_proof Nat.Internal.SOM.Poly.add_denote by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Nat.Internal.SOM.Poly.mul_denote.go._f by_constructive_rules keeping_private_names
port_private_declaration Nat.Internal.SOM.Poly.mul_denote.go by_constructive_rules keeping_private_names
port_proof Nat.Internal.SOM.Poly.mul_denote by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.SOM.Expr.toPoly_denote by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.SOM.Expr.eq_of_toPoly_eq by_constructive_rules keeping_private_names with_pinned_visibility

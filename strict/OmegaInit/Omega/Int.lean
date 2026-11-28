/-
Copyright (c) 2023 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Data.Fin.Basic
public import OmegaInit.Data.Int.DivMod.Basic
public import OmegaInit.WF
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Int.Bitwise.Lemmas
import OmegaInit.Data.Fin.Lemmas
import OmegaInit.PropLemmas

port_proof Lean.Omega.Int.ofNat_pow
port_proof Lean.Omega.Int.pos_pow_of_pos by_constructive_casts
port_proof Lean.Omega.Int.ofNat_pos by_constructive_casts
port_proof Lean.Omega.Int.ofNat_pos_of_pos
port_proof Lean.Omega.Int.natCast_ofNat
port_proof Lean.Omega.Int.ofNat_lt_of_lt
port_proof Lean.Omega.Int.ofNat_le_of_le
port_proof Lean.Omega.Int.ofNat_shiftLeft_eq by_constructive_casts
port_proof Lean.Omega.Int.ofNat_shiftRight_eq_div_pow by_constructive_casts
port_proof Lean.Omega.Int.emod_ofNat_nonneg
port_proof Lean.Omega.Int.lt_of_not_ge
port_proof Lean.Omega.Int.lt_of_not_le
port_proof Lean.Omega.Int.not_le_of_lt
port_proof Lean.Omega.Int.lt_le_asymm
port_proof Lean.Omega.Int.le_lt_asymm
port_proof Lean.Omega.Int.le_of_not_gt
port_proof Lean.Omega.Int.not_lt_of_ge
port_proof Lean.Omega.Int.le_of_not_lt
port_proof Lean.Omega.Int.not_lt_of_le
port_proof Lean.Omega.Int.add_congr
port_proof Lean.Omega.Int.mul_congr
port_proof Lean.Omega.Int.mul_congr_left
port_proof Lean.Omega.Int.sub_congr
port_proof Lean.Omega.Int.neg_congr
port_proof Lean.Omega.Int.lt_of_gt
port_proof Lean.Omega.Int.le_of_ge by_reflexivity
port_proof Lean.Omega.Int.ofNat_mul_nonneg
port_proof Lean.Omega.Int.ofNat_sub_eq_zero
port_proof Lean.Omega.Int.ofNat_sub_dichotomy by_constructive_casts
port_proof Lean.Omega.Int.ofNat_congr
port_proof Lean.Omega.Int.ofNat_sub_sub
port_alternative_proof Lean.Omega.Int.ofNat_min from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Omega.Int.ofNat_max from OmegaChecks.InitPort.Alternatives.Logic
port_proof Int.natAbs.eq_def

namespace Omega.Lean.Omega.Int

public theorem ofNat_natAbs (a : Omega.Int) :
    Eq (Omega.Int.ofNat a.natAbs)
      (@ite Omega.Int ((Omega.Int.ofNat Nat.zero).le a) (Omega.Int.decLe _ a) a a.neg) :=
  (@Decidable.em _ (Omega.Int.decLe (Omega.Int.ofNat Nat.zero) a)).elim
    (fun h => (Omega.Int.natAbs_of_nonneg h).trans (ite_eq_left h).symm)
    (fun h => (Omega.Int.ofNat_natAbs_of_nonpos (Omega.Int.le_of_lt (Omega.Int.not_le.mp h))).trans
      (ite_eq_right h).symm)

end Omega.Lean.Omega.Int

port_proof Lean.Omega.Int.natAbs_dichotomy by_constructive_casts
port_proof Lean.Omega.Int.neg_le_natAbs

namespace Omega.Lean.Omega.Int

public theorem add_le_iff_le_sub {a b c : Omega.Int} : Iff ((a.add b).le c) (a.le (c.sub b)) :=
  ⟨Omega.Int.le_sub_right_of_add_le, Omega.Int.add_le_of_le_sub_right⟩


public theorem le_add_iff_sub_le {a b c : Omega.Int} : Iff (a.le (b.add c)) ((a.sub c).le b) :=
  ⟨fun h => Eq.subst (motive := (a.sub c).le) (Omega.Int.add_sub_cancel b c)
      (Omega.Int.sub_le_sub_right h c),
    fun h => Eq.subst (motive := fun x => x.le (b.add c)) (Omega.Int.sub_add_cancel a c)
      (Omega.Int.add_le_add_right h c)⟩

end Omega.Lean.Omega.Int

port_proof Lean.Omega.Int.add_le_zero_iff_le_neg by_constructive_casts
port_proof Lean.Omega.Int.add_le_zero_iff_le_neg' by_constructive_casts
port_proof Lean.Omega.Int.add_nonneg_iff_neg_le by_constructive_casts
port_proof Lean.Omega.Int.add_nonneg_iff_neg_le' by_constructive_casts
port_proof Lean.Omega.Int.ofNat_fst_mk
port_proof Lean.Omega.Int.ofNat_snd_mk
port_proof Lean.Omega.Nat.lt_of_gt
port_proof Lean.Omega.Nat.le_of_ge by_reflexivity
port_proof Lean.Omega.Fin.ne_iff_lt_or_gt by_constructive_casts
port_proof Lean.Omega.Fin.lt_or_gt_of_ne
port_proof Lean.Omega.Fin.not_le
port_proof Lean.Omega.Fin.not_lt
port_proof Lean.Omega.Fin.lt_of_not_le
port_proof Lean.Omega.Fin.le_of_not_lt
port_proof Lean.Omega.Fin.ofNat_val_add
port_proof Lean.Omega.Fin.ofNat_val_sub
port_proof Lean.Omega.Fin.ofNat_val_mul
port_proof Lean.Omega.Fin.ofNat_val_natCast
port_proof Lean.Omega.Prod.of_lex
port_alternative_proof Lean.Omega.Prod.of_not_lex from OmegaChecks.InitPort.Alternatives.Logic
port_proof Lean.Omega.Prod.fst_mk
port_proof Lean.Omega.Prod.snd_mk

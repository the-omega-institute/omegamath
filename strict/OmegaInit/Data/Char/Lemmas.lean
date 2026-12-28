/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Char.Basic
public import OmegaInit.Ext
import OmegaInit.Data.UInt.Lemmas
import OmegaInit.Data.String.Bootstrap
import OmegaInit.Data.Bool

port_private_declaration Char.eq_of_val_eq.match_1_1
port_proof Char.eq_of_val_eq by_constructive_rules
port_proof Char.le_def by_constructive_rules
port_proof Char.lt_def by_constructive_rules
port_proof Char.lt_iff_val_lt_val by_constructive_rules
port_proof Char.not_le by_constructive_rules
port_proof Char.not_lt by_constructive_rules

namespace Omega.Char

public protected theorem le_refl (a : Char) : Char.le a a := UInt32.le_refl a.val
public protected theorem lt_irrefl (a : Char) : Not (Char.lt a a) := UInt32.lt_irrefl a.val

end Omega.Char

port_proof Char.le_trans by_constructive_rules
port_proof Char.lt_trans by_constructive_rules
port_proof Char.le_total by_constructive_rules
port_proof Char.le_antisymm by_constructive_rules
port_proof Char.lt_asymm by_constructive_rules
port_proof Char.ne_of_lt by_constructive_rules
port_proof Char.ltIrrefl by_constructive_rules
port_proof Char.leRefl by_constructive_rules
port_definition Char.leTrans with_native_code with_pinned_visibility
port_definition Char.ltTrans with_native_code with_pinned_visibility

namespace Omega.Char

private theorem notLTChain {a b c : Char} (ab : Not (Char.lt a b)) (bc : Not (Char.lt b c)) : Not (Char.lt a c) :=
  Char.not_lt.mpr (Char.le_trans (Char.not_lt.mp bc) (Char.not_lt.mp ab))

end Omega.Char

port_private_declaration Char.notLTTrans._proof_1 using @Omega.Char.notLTChain
port_definition Char.notLTTrans with_native_code keeping_private_names with_pinned_visibility
port_proof Char.leAntisymm by_constructive_rules

namespace Omega.Char

private theorem trichotomy : Std.Trichotomous Char.lt where
  trichotomous _ _ h k := Char.le_antisymm (Char.not_lt.mp k) (Char.not_lt.mp h)

end Omega.Char

port_proof Char.ltTrichotomous using Omega.Char.trichotomy
port_proof Char.notLTAntisymm by_constructive_rules
port_proof Char.ltAsymm by_constructive_rules
port_proof Char.leTotal by_constructive_rules

namespace Omega.Char

public theorem notLTTotal : Std.Total (fun a b => Not (Char.lt a b)) where
  total x y := (Char.le_total y x).elim
    (fun yx => Or.inl (Char.not_lt.mpr yx)) (fun xy => Or.inr (Char.not_lt.mpr xy))

end Omega.Char

port_proof Char.ofNat.eq_1 by_reflexivity with_pinned_visibility
port_proof Char.isDigit.eq_1 by_reflexivity with_pinned_visibility
port_proof Char.ofNat_toNat by_constructive_rules
port_proof Char.toUInt8_val by_reflexivity
port_proof Char.toString_eq_singleton by_reflexivity
port_proof Char.toNat_val by_reflexivity
port_proof Char.val_inj by_constructive_rules

namespace Omega.Char

public theorem toNat_inj {c d : Char} : Iff (Eq c.toNat d.toNat) (Eq c d) :=
  Iff.intro (fun h => Char.ext (UInt32.toNat.inj h)) (congrArg Char.toNat)

public theorem isDigit_iff_toNat {c : Char} :
    Iff (Eq c.isDigit Bool.true)
      (And (Nat.le (Char.ofNat 48).toNat c.toNat) (Nat.le c.toNat (Char.ofNat 57).toNat)) :=
  let lo := UInt32.decLe (Char.ofNat 48).val c.val
  let hi := UInt32.decLe c.val (Char.ofNat 57).val
  Iff.intro (fun h => (Bool.and_eq_true_iff.mp h).elim fun l r =>
    And.intro (@of_decide_eq_true _ lo l) (@of_decide_eq_true _ hi r))
    (fun h => Bool.and_eq_true_iff.mpr (And.intro (@decide_eq_true _ lo h.left) (@decide_eq_true _ hi h.right)))

end Omega.Char

port_proof Char.toNat_mk by_reflexivity
attribute [instance] Omega.Char.ltIrrefl Omega.Char.leRefl Omega.Char.leTrans Omega.Char.ltTrans
  Omega.Char.leAntisymm Omega.Char.ltTrichotomous Omega.Char.ltAsymm Omega.Char.leTotal

port_private_declaration Char.toNat_inj._simp_1_1 by_reflexivity
port_private_declaration Char.toNat_mk._simp_1_1 by_reflexivity
port_private_declaration Char.le_refl._simp_1_1 by_reflexivity
port_private_declaration Char.isDigit_iff_toNat._simp_1_2 by_reflexivity
attribute [defeq] Omega.Char.toString_eq_singleton Omega.Char.isDigit.eq_1 Omega.Char.toNat_val
  Omega.Char.toUInt8_val Omega.Char.ofNat.eq_1
  Omega.Char.toNat_mk._simp_1_1
  Omega.Char.toNat_inj._simp_1_1
attribute [simp] Omega.Char.ofNat_toNat Omega.Char.toUInt8_val Omega.Char.toString_eq_singleton
  Omega.Char.toNat_val Omega.Char.toNat_mk
port_deprecation Char.eq_of_val_eq
port_deprecation Char.lt_iff_val_lt_val
port_deprecation Char.notLTAntisymm
port_deprecation Char.notLTTotal

/- The pinned simp helpers below use propositional extensionality to produce
equalities of propositions. The strict proofs above use the equivalences:
* Char.not_le._simp_1 and Char.not_lt._simp_1 turn the complement of one
  character comparison into equality with the reverse comparison.
* Char.le_refl._simp_1 and Char.lt_irrefl._simp_1 equate a reflexive comparison
  to True and an irreflexive one to False.
* Char.toNat_inj._simp_1_2 equates character equality with UInt32 value equality.
  Char.toNat_inj._simp_1_3 equates UInt32 equality with equality of its natural values. -/

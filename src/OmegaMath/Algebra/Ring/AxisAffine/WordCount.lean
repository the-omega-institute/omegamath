/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.AxisAffine.ClosedWord
public import OmegaMath.Algebra.Ring.AxisAffine.Count

/-!
Omega original.

The idempotent closed words over the field with four elements: 125 in all, of which 64, 48, 12
and 1 keep none, one, two and three of the three axes.
-/

noncomputable section

@[expose] public section

namespace Omega

open FiniteCount

/-- The field with four elements has four elements. -/
theorem F4.hasCard : HasCard (Eq (α := F4)) 4 :=
  HasCount.image eqEquivalence (HasCard.prod eqEquivalence eqEquivalence hasCard_bool hasCard_bool)
    (fun p => F4.ofBits p.fst p.snd) (fun _ _ => True.intro)
    (fun p q _ _ e => (congrArg (fun b => F4.ofBits b p.snd) e.left).trans
      (congrArg (F4.ofBits q.fst) e.right))
    (fun p _ _ _ e =>
      ⟨(F4.high_ofBits p.fst p.snd).symm.trans ((congrArg F4.high e).trans (F4.high_ofBits _ _)),
      (F4.low_ofBits p.fst p.snd).symm.trans ((congrArg F4.low e).trans (F4.low_ofBits _ _))⟩)
    (fun a _ => ⟨⟨a.high, a.low⟩, True.intro, (F4.ofBits_high_low a).symm⟩)

namespace ClosedWord

/-- The three axes are numbered in their order. -/
theorem Axis.hasNumbering : HasNumbering (Eq (α := Axis)) 3 :=
  ⟨Axis.rec .zero (.succ .zero) (.succ (.succ .zero)),
    FiniteIndex.extend .first (FiniteIndex.extend .second (FiniteIndex.extend .third
      (fun i => False.elim (FiniteIndex.elimZero i)))),
    fun _ _ e => congrArg _ e, Axis.rec rfl rfl rfl,
    FiniteIndex.all_succ rfl (FiniteIndex.all_succ rfl (FiniteIndex.all_succ rfl
      (fun i => False.elim (FiniteIndex.elimZero i))))⟩

namespace Word

private theorem count_words {P : AxisAffine Axis F4 → Prop} {n : Nat}
    (h : HasCount (AxisAffine.Same F4.ring.toRingOps) P n) {Q : Word → Prop}
    (same : ∀ W : Word, Iff (P W.toAxisAffine) (Q W))
    (respects : Respects (AxisAffine.Same F4.ring.toRingOps) P) :
    HasCount (Eq (α := Word)) Q n :=
  have back (S : AxisAffine Axis F4) := toAxisAffine_ofAxisAffine S
  have eqv := AxisAffine.sameEquivalence (ι := Axis) F4.toRingLaws
  HasCount.image eqEquivalence h ofAxisAffine
    (fun S p => (same _).mp (respects _ _ (eqv.symm (back S)) p))
    (fun S T _ _ e => (same_toAxisAffine_iff _ _).mp
      (eqv.trans (back S) (eqv.trans e (eqv.symm (back T)))))
    (fun S T _ _ e => eqv.trans (eqv.symm (back S))
      (eqv.trans ((same_toAxisAffine_iff _ _).mpr e) (back T)))
    (fun W q => ⟨W.toAxisAffine, (same W).mpr q, (same_toAxisAffine_iff _ _).mp
      (eqv.symm (back W.toAxisAffine))⟩)

private theorem respects_idempotent :
    Respects (AxisAffine.Same F4.ring.toRingOps) (AxisAffine.Idempotent (ι := Axis)
      F4.ring.toRingOps) := fun _ _ e h =>
  have eqv := AxisAffine.sameEquivalence (ι := Axis) F4.toRingLaws
  eqv.trans (eqv.symm (AxisAffine.comp_congr F4.toRingLaws e e)) (eqv.trans h e)

/-- **There are `5 ^ 3 = 125` idempotent words.** -/
theorem hasCount_idempotent : HasCount (Eq (α := Word)) Idempotent 125 :=
  count_words ((AxisAffine.card_idempotents_eq_iff F4.toRingLaws Axis.hasNumbering
      (Nat.zero_lt_succ _) F4.hasCard).mpr ⟨F4.zero_ne_one, F4.onlyTrivialIdempotents⟩)
    idempotent_toAxisAffine_iff respects_idempotent

/-- **Exactly `C(3, r) * 4 ^ (3 - r)` idempotent words keep `r` axes.** -/
theorem hasCount_idempotent_of_rank (r : Nat) : HasCount (Eq (α := Word))
    (fun P => And P.Idempotent (HasCount (Eq (α := Axis)) P.Keeps r))
    (Nat.mul (Nat.binomial 3 r) (Nat.pow 4 (Nat.sub 3 r))) :=
  count_words (AxisAffine.card_idempotents_of_rank F4.toRingLaws Axis.hasNumbering F4.hasCard
      F4.zero_ne_one F4.onlyTrivialIdempotents r)
    (fun W => ⟨fun h => ⟨(idempotent_toAxisAffine_iff W).mp h.left, h.right⟩,
      fun h => ⟨(idempotent_toAxisAffine_iff W).mpr h.left, h.right⟩⟩)
    (fun _ _ e h => ⟨respects_idempotent _ _ e h.left,
      h.right.congr (fun i => ⟨fun k => (e i).left.symm.trans k, fun k => (e i).left.trans k⟩)⟩)

/-- No axis is kept by 64 idempotent words, one by 48, two by 12, and all three by one, which
makes 125 together. -/
theorem idempotent_rank_values :
    And (Eq (Nat.add 64 (Nat.add 48 (Nat.add 12 1))) 125)
    (And (Eq (Nat.mul (Nat.binomial 3 0) (Nat.pow 4 3)) 64)
      (And (Eq (Nat.mul (Nat.binomial 3 1) (Nat.pow 4 2)) 48)
        (And (Eq (Nat.mul (Nat.binomial 3 2) (Nat.pow 4 1)) 12)
          (Eq (Nat.mul (Nat.binomial 3 3) (Nat.pow 4 0)) 1)))) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Word
end ClosedWord
end Omega

/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Code

/-!
Omega original.

The signed complement of six-bit words. Each axis holds a high bit `g` and a low bit `p`, and
the complement sends `(g, p)` to `(1 - p, 1 - g)`. It exchanges bitwise "and" with bitwise
"or", and it fixes exactly the words with `g ≠ p` on every axis.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace F4

/-- Bitwise "and" of the two bits. -/
def meet (a b : F4) : F4 := ofBits (a.high.and b.high) (a.low.and b.low)

/-- Bitwise "or" of the two bits. -/
def join (a b : F4) : F4 := ofBits (a.high.or b.high) (a.low.or b.low)

/-- The signed complement, which sends the bits `(g, p)` to `(1 - p, 1 - g)`. -/
def complement (a : F4) : F4 := ofBits a.low.not a.high.not

/-- The signed complement is an involution. -/
theorem complement_complement (a : F4) : Eq a.complement.complement a :=
  F4.rec rfl rfl rfl rfl a

/-- The signed complement sends "and" to "or". -/
theorem complement_meet : ∀ a b : F4,
    Eq (a.meet b).complement (a.complement.join b.complement) :=
  eq_of_all₂ (f := fun a b => complement (meet a b))
    (g := fun a b => join (complement a) (complement b)) rfl

/-- The signed complement sends "or" to "and". -/
theorem complement_join : ∀ a b : F4,
    Eq (a.join b).complement (a.complement.meet b.complement) :=
  eq_of_all₂ (f := fun a b => complement (join a b))
    (g := fun a b => meet (complement a) (complement b)) rfl

private theorem absurd_beq {a b : F4} {p : Prop} (h : Eq (beq a b) .false) (e : Eq a b) : p :=
  False.elim (Bool.ne_false_of_eq_true ((beq_eq_true_iff a b).mpr e) h)

private theorem absurd_bool {p : Prop} (h : Eq Bool.false Bool.true) : p :=
  False.elim (Bool.ne_false_of_eq_true h rfl)

/-- The two bits are equal exactly for the codes zero and three. -/
theorem high_eq_low_iff (a : F4) : Iff (Eq a.high a.low) (Or (Eq a zero) (Eq a three)) :=
  Iff.intro
    (F4.rec (motive := fun a => Eq (high a) (low a) → Or (Eq a zero) (Eq a three))
      (fun _ => Or.inl rfl) absurd_bool (fun h => absurd_bool h.symm) (fun _ => Or.inr rfl) a)
    (Or.rec (fun h => Eq.subst (motive := fun a => Eq (high a) (low a)) h.symm rfl)
      (fun h => Eq.subst (motive := fun a => Eq (high a) (low a)) h.symm rfl))

/-- The two bits differ exactly for the codes one and two. -/
theorem high_ne_low_iff (a : F4) :
    Iff (Not (Eq a.high a.low)) (Or (Eq a one) (Eq a two)) :=
  Iff.intro
    (F4.rec (motive := fun a => Not (Eq (high a) (low a)) → Or (Eq a one) (Eq a two))
      (fun h => False.elim (h rfl)) (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)
      (fun h => False.elim (h rfl)) a)
    (Or.rec (fun h => Eq.subst (motive := fun a => Not (Eq (high a) (low a))) h.symm absurd_bool)
      (fun h => Eq.subst (motive := fun a => Not (Eq (high a) (low a))) h.symm
        (fun e => absurd_bool e.symm)))

/-- The signed complement fixes an element exactly when its two bits differ. -/
theorem complement_eq_self_iff (a : F4) :
    Iff (Eq a.complement a) (Not (Eq a.high a.low)) :=
  F4.rec (motive := fun a => Iff (Eq (complement a) a) (Not (Eq (high a) (low a))))
    (Iff.intro (absurd_beq rfl) (fun h => False.elim (h rfl)))
    (Iff.intro (fun _ => absurd_bool) (fun _ => rfl))
    (Iff.intro (fun _ e => absurd_bool e.symm) (fun _ => rfl))
    (Iff.intro (absurd_beq rfl) (fun h => False.elim (h rfl))) a

/-- An element joined with its signed complement has both bits set exactly when its two bits
are equal. -/
theorem join_complement_eq_three_iff (a : F4) :
    Iff (Eq (a.join a.complement) three) (Eq a.high a.low) :=
  F4.rec (motive := fun a => Iff (Eq (join a (complement a)) three) (Eq (high a) (low a)))
    (Iff.intro (fun _ => rfl) (fun _ => rfl))
    (Iff.intro (absurd_beq rfl) absurd_bool)
    (Iff.intro (absurd_beq rfl) (fun e => absurd_bool e.symm))
    (Iff.intro (fun _ => rfl) (fun _ => rfl)) a

/-- An element met with its signed complement has both bits clear exactly when its two bits
are equal. -/
theorem meet_complement_eq_zero_iff (a : F4) :
    Iff (Eq (a.meet a.complement) zero) (Eq a.high a.low) :=
  F4.rec (motive := fun a => Iff (Eq (meet a (complement a)) zero) (Eq (high a) (low a)))
    (Iff.intro (fun _ => rfl) (fun _ => rfl))
    (Iff.intro (absurd_beq rfl) absurd_bool)
    (Iff.intro (absurd_beq rfl) (fun e => absurd_bool e.symm))
    (Iff.intro (fun _ => rfl) (fun _ => rfl)) a

/-- No affine map of an axis is the signed complement. -/
theorem complement_not_affine (f : ClosedWord.AxisMap) :
    Not (∀ a, Eq (f.act a) a.complement) :=
  fun h =>
    have found : Eq f ⟨two, three⟩ :=
      ClosedWord.AxisMap.eq_of_act (g := ⟨two, three⟩) (h zero) (h one)
    absurd_beq rfl ((h two).symm.trans (congrArg (fun g => ClosedWord.AxisMap.act g two) found))

end F4

namespace ClosedWord.Point

/-- Bitwise "and" of two six-bit words. -/
def meet : Point → Point → Point := map₂ F4.meet

/-- Bitwise "or" of two six-bit words. -/
def join : Point → Point → Point := map₂ F4.join

/-- The signed complement of a six-bit word, computed on each axis. -/
def complement : Point → Point := map F4.complement

/-- The signed complement of six-bit words is an involution. -/
theorem complement_complement (x : Point) : Eq x.complement.complement x :=
  ext (Axis.rec (F4.complement_complement x.first) (F4.complement_complement x.second)
    (F4.complement_complement x.third))

/-- The signed complement sends bitwise "and" to bitwise "or". -/
theorem complement_meet (x y : Point) :
    Eq (x.meet y).complement (x.complement.join y.complement) :=
  ext (Axis.rec (F4.complement_meet x.first y.first) (F4.complement_meet x.second y.second)
    (F4.complement_meet x.third y.third))

/-- The signed complement sends bitwise "or" to bitwise "and". -/
theorem complement_join (x y : Point) :
    Eq (x.join y).complement (x.complement.meet y.complement) :=
  ext (Axis.rec (F4.complement_join x.first y.first) (F4.complement_join x.second y.second)
    (F4.complement_join x.third y.third))

/-- The signed complement fixes a word exactly when the two bits differ on every axis. -/
theorem complement_eq_self_iff (x : Point) :
    Iff (Eq x.complement x) (∀ i, Not (Eq (x.get i).high (x.get i).low)) :=
  Iff.intro
    (fun h => Axis.rec
      ((F4.complement_eq_self_iff x.first).mp (congrArg first h))
      ((F4.complement_eq_self_iff x.second).mp (congrArg second h))
      ((F4.complement_eq_self_iff x.third).mp (congrArg third h)))
    (fun h => ext (Axis.rec ((F4.complement_eq_self_iff x.first).mpr (h .first))
      ((F4.complement_eq_self_iff x.second).mpr (h .second))
      ((F4.complement_eq_self_iff x.third).mpr (h .third))))

/-- A word joined with its signed complement has all six bits set, the word of code `63`,
exactly when the two bits are equal on every axis. -/
theorem join_complement_eq_top_iff (x : Point) :
    Iff (Eq (x.join x.complement) (const .three)) (∀ i, Eq (x.get i).high (x.get i).low) :=
  Iff.intro
    (fun h => Axis.rec
      ((F4.join_complement_eq_three_iff x.first).mp (congrArg first h))
      ((F4.join_complement_eq_three_iff x.second).mp (congrArg second h))
      ((F4.join_complement_eq_three_iff x.third).mp (congrArg third h)))
    (fun h => ext (Axis.rec ((F4.join_complement_eq_three_iff x.first).mpr (h .first))
      ((F4.join_complement_eq_three_iff x.second).mpr (h .second))
      ((F4.join_complement_eq_three_iff x.third).mpr (h .third))))

/-- A word met with its signed complement is zero exactly when the two bits are equal on
every axis. -/
theorem meet_complement_eq_zero_iff (x : Point) :
    Iff (Eq (x.meet x.complement) zero) (∀ i, Eq (x.get i).high (x.get i).low) :=
  Iff.intro
    (fun h => Axis.rec
      ((F4.meet_complement_eq_zero_iff x.first).mp (congrArg first h))
      ((F4.meet_complement_eq_zero_iff x.second).mp (congrArg second h))
      ((F4.meet_complement_eq_zero_iff x.third).mp (congrArg third h)))
    (fun h => ext (Axis.rec ((F4.meet_complement_eq_zero_iff x.first).mpr (h .first))
      ((F4.meet_complement_eq_zero_iff x.second).mpr (h .second))
      ((F4.meet_complement_eq_zero_iff x.third).mpr (h .third))))

/-- A word takes one of two values on each axis exactly when its code is one of the eight
codes built from them. -/
theorem two_valued_iff (a b : F4) (x : Point) :
    Iff (∀ i, Or (Eq (x.get i) a) (Eq (x.get i) b))
      (Or (Eq x.code (mk a a a).code) (Or (Eq x.code (mk b a a).code)
      (Or (Eq x.code (mk a b a).code) (Or (Eq x.code (mk b b a).code)
      (Or (Eq x.code (mk a a b).code) (Or (Eq x.code (mk b a b).code)
      (Or (Eq x.code (mk a b b).code) (Eq x.code (mk b b b).code)))))))) :=
  have make {u v w : F4} (h₁ : Eq x.first u) (h₂ : Eq x.second v) (h₃ : Eq x.third w) :
      Eq x.code (mk u v w).code :=
    congrArg code (ext (y := mk u v w) (Axis.rec h₁ h₂ h₃))
  have read {u v w : F4} (h₁ : Or (Eq u a) (Eq u b)) (h₂ : Or (Eq v a) (Eq v b))
      (h₃ : Or (Eq w a) (Eq w b)) (h : Eq x.code (mk u v w).code) :
      ∀ i, Or (Eq (x.get i) a) (Eq (x.get i) b) :=
    Eq.subst (motive := fun y => ∀ i, Or (Eq (get y i) a) (Eq (get y i) b))
      ((code_eq_iff x (mk u v w)).mp h).symm (Axis.rec h₁ h₂ h₃)
  have isA : Or (Eq a a) (Eq a b) := Or.inl rfl
  have isB : Or (Eq b a) (Eq b b) := Or.inr rfl
  Iff.intro
    (fun h => Or.elim (h .third)
      (fun h₃ => Or.elim (h .second)
        (fun h₂ => Or.elim (h .first)
          (fun h₁ => Or.inl (make h₁ h₂ h₃))
          (fun h₁ => Or.inr (Or.inl (make h₁ h₂ h₃))))
        (fun h₂ => Or.elim (h .first)
          (fun h₁ => Or.inr (Or.inr (Or.inl (make h₁ h₂ h₃))))
          (fun h₁ => Or.inr (Or.inr (Or.inr (Or.inl (make h₁ h₂ h₃)))))))
      (fun h₃ => Or.elim (h .second)
        (fun h₂ => Or.elim (h .first)
          (fun h₁ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (make h₁ h₂ h₃))))))
          (fun h₁ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (make h₁ h₂ h₃))))))))
        (fun h₂ => Or.elim (h .first)
          (fun h₁ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl (make h₁ h₂ h₃))))))))
          (fun h₁ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (make h₁ h₂ h₃)))))))))))
    (Or.rec (read isA isA isA) (Or.rec (read isB isA isA) (Or.rec (read isA isB isA)
      (Or.rec (read isB isB isA) (Or.rec (read isA isA isB) (Or.rec (read isB isA isB)
      (Or.rec (read isA isB isB) (read isB isB isB))))))))

/-- The fixed words of the signed complement are exactly the eight words with codes `21`,
`22`, `25`, `26`, `37`, `38`, `41` and `42`. -/
theorem complement_eq_self_iff_code (x : Point) :
    Iff (Eq x.complement x)
      (Or (Eq x.code 21) (Or (Eq x.code 22) (Or (Eq x.code 25) (Or (Eq x.code 26)
      (Or (Eq x.code 37) (Or (Eq x.code 38) (Or (Eq x.code 41) (Eq x.code 42)))))))) :=
  (complement_eq_self_iff x).trans
    (Iff.trans (Iff.intro (fun h i => (F4.high_ne_low_iff (x.get i)).mp (h i))
      (fun h i => (F4.high_ne_low_iff (x.get i)).mpr (h i))) (two_valued_iff .one .two x))

/-- A word joined with its signed complement has code `63` exactly when its own code is one of
the eight numbers `0`, `3`, `12`, `15`, `48`, `51`, `60` and `63`. -/
theorem join_complement_eq_top_iff_code (x : Point) :
    Iff (Eq (x.join x.complement).code 63)
      (Or (Eq x.code 0) (Or (Eq x.code 3) (Or (Eq x.code 12) (Or (Eq x.code 15)
      (Or (Eq x.code 48) (Or (Eq x.code 51) (Or (Eq x.code 60) (Eq x.code 63)))))))) :=
  (code_eq_iff (x.join x.complement) (const .three)).trans ((join_complement_eq_top_iff x).trans
    (Iff.trans (Iff.intro (fun h i => (F4.high_eq_low_iff (x.get i)).mp (h i))
      (fun h i => (F4.high_eq_low_iff (x.get i)).mpr (h i))) (two_valued_iff .zero .three x)))

/-- The signed complement is not the action of any word. -/
theorem complement_ne_act (P : Word) : Not (∀ x, Eq (P.act x) x.complement) :=
  fun h => F4.complement_not_affine (P.axis .first)
    (fun a => congrArg first (h (const a)))

end ClosedWord.Point
end Omega

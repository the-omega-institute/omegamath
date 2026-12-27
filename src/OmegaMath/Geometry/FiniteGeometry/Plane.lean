/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Geometry.FiniteGeometry.Pairing

/-!
Omega original.

Pairings of the vectors of the plane `K ^ 2`. If two is not zero in `K`, exchanging the two axes and
sending the line of `(x, y)` to the line of `(x, -y)` when `x` and `y` are both nonzero pairs the
lines without a fixed one.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteGeometry

open Omega Omega.FiniteCount Omega.FiniteIndex Subspace

variable {A : Type u} {relation : A → A → Prop} {R : RingOps A relation} {q : Nat}

/-- The number of coordinates of a plane. -/
abbrev two : Nat := Nat.zero.succ.succ

/-- The first coordinate of a vector of the plane. -/
def fst {A : Type u} (v : Vec A two) : A := v .zero

/-- The second coordinate of a vector of the plane. -/
def snd {A : Type u} (v : Vec A two) : A := v (.succ .zero)

/-- The vector of the plane with the given coordinates. -/
def pair {A : Type u} (x y : A) : Vec A two :=
  extend x (extend y (fun i => False.elim (elimZero i)))

/-- Vectors of the plane are equal when both coordinates are. -/
theorem vecEq_two {v w : Vec A two} (h : R.eqv (fst v) (fst w)) (g : R.eqv (snd v) (snd w)) :
    VecEq R v w :=
  all_succ (p := fun i => R.eqv (v i) (w i)) h
    (all_succ (p := fun i => R.eqv (v i.succ) (w i.succ)) g (fun i => False.elim (elimZero i)))

/-- **Two vectors on different lines span the plane.** -/
theorem spans_plane (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    {u w : Vec A two} (nonzero : Not (VecEq R u (zero R)))
    (off : Not (Exists fun a => VecEq R w (smul R a u))) (v : Vec A two) :
    Exists fun a => Exists fun b => VecEq R v (combine R u w a b) :=
  have hS := scalarEquivalence law
  have hcard := hK.hasCard hS
  have injective (p p' : Prod A A) (e : VecEq R (combine R u w p.fst p.snd)
      (combine R u w p'.fst p'.snd)) : Both R.eqv R.eqv p p' :=
    match (HasNumbering.tested hS hK R.zero).or_not (R.sub p.snd p'.snd) with
    | .inl z =>
      have same : R.eqv p.snd p'.snd := (law.sub_eq_zero_iff _ _).mp z
      ⟨smul_injective law div hK nonzero (fun i => law.add_right_cancel
        (law.trans (e i) (law.add_left _ (law.mul_right (law.symm same) (w i))))), same⟩
    | .inr n =>
      let ⟨c, hc⟩ := div.right _ n
      have move (i : FiniteIndex two) : R.eqv (R.mul (R.sub p.snd p'.snd) (w i))
          (R.mul (R.sub p'.fst p.fst) (u i)) :=
        law.add_left_cancel (a := R.mul p.fst (u i))
          (law.trans (law.trans (law.add_left _ (law.sub_mul _ _ (w i)))
            (law.trans (law.symm (law.add_assoc _ _ _)) (law.trans (law.add_right (e i) _)
              (law.add_sub_cancel _ _))))
            (law.symm (law.trans (law.add_left _ (law.sub_mul _ _ (u i)))
              (law.add_sub_cancel_left _ _))))
      False.elim (off ⟨R.mul c (R.sub p'.fst p.fst), fun i => law.symm (law.trans
        (law.mul_assoc c _ (u i)) (law.trans (law.mul_left c (law.symm (move i)))
          (law.inverse_mul_cancel hc (w i))))⟩)
  let ⟨p, _, e⟩ := HasCount.onto_of_injective (vecEquivalence law)
    (P := fun _ : Prod A A => True) (Q := fun _ : Vec A two => True)
    (fun p => combine R u w p.fst p.snd) (fun _ _ => True.intro)
    (fun _ _ _ _ e _ => law.add_congr (law.mul_right e.left _) (law.mul_right e.right _))
    (fun p p' _ _ e => injective p p' e) (fun _ _ _ _ => True.intro)
    (HasCard.prod hS hS hcard hcard)
    (Eq.subst (motive := fun t => HasCard (VecEq (d := two) R) (Nat.mul t q)) (Nat.one_mul q)
      (hasCard_vectors law hK two)) (b := v) True.intro
  ⟨p.fst, p.snd, e⟩

/-- **A proper subspace of the plane with a nonzero vector is the line of that vector.** -/
theorem isSpan_of_proper (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    {U : Subspace R two} {u v : Vec A two} (hu : U.Has u) (nonzero : Not (VecEq R u (zero R)))
    (missed : Not (U.Has v)) : U.IsSpan u :=
  let ⟨L, hL⟩ := exists_span law hK u
  fun x => ⟨fun hx => match L.has_or_not x with
      | .inl h => (hL x).mp h
      | .inr n =>
        let ⟨a, b, e⟩ := spans_plane law div hK nonzero (fun h => n ((hL x).mpr h)) v
        False.elim (missed (has_congr ((vecEquivalence law).symm e)
          (has_add (has_smul a hu) (has_smul b hx)))),
    fun ⟨a, e⟩ => has_congr ((vecEquivalence law).symm e) (has_smul a hu)⟩

/-- The vectors related to `(x, y)` are those with second coordinate zero if `x = 0`, those with
first coordinate zero if `y = 0`, and the multiples of `(x, -y)` if neither is zero. -/
def Reflected (R : RingOps A relation) (u v : Vec A two) : Prop :=
  And (R.eqv (fst u) R.zero → R.eqv (snd v) R.zero)
    (And (R.eqv (snd u) R.zero → R.eqv (fst v) R.zero)
      (Not (R.eqv (fst u) R.zero) → Not (R.eqv (snd u) R.zero) → Exists fun a =>
        And (R.eqv (fst v) (R.mul a (fst u))) (R.eqv (snd v) (R.mul a (R.neg (snd u))))))

private theorem linear_reflected (law : R.Laws) (u : Vec A two) : IsLinear R (Reflected R u) :=
  ⟨fun _ _ e h => ⟨fun z => law.symm_trans (e _) (h.left z),
      fun z => law.symm_trans (e _) (h.right.left z), fun n n' =>
        let ⟨a, p, r⟩ := h.right.right n n'
        ⟨a, law.symm_trans (e _) p, law.symm_trans (e _) r⟩⟩,
    ⟨fun _ => law.refl _, fun _ => law.refl _, fun _ _ => ⟨R.zero, law.symm (law.zero_mul _),
      law.symm (law.zero_mul _)⟩⟩,
    fun _ _ h g => ⟨fun z => law.trans (law.add_congr (h.left z) (g.left z)) (law.add_zero _),
      fun z => law.trans (law.add_congr (h.right.left z) (g.right.left z)) (law.add_zero _),
      fun n n' =>
        let ⟨a, p, r⟩ := h.right.right n n'
        let ⟨b, p', r'⟩ := g.right.right n n'
        ⟨R.add a b, law.trans (law.add_congr p p') (law.symm (law.add_mul a b _)),
          law.trans (law.add_congr r r') (law.symm (law.add_mul a b _))⟩⟩,
    fun c _ h => ⟨fun z => law.trans (law.mul_left c (h.left z)) (law.mul_zero c),
      fun z => law.trans (law.mul_left c (h.right.left z)) (law.mul_zero c), fun n n' =>
        let ⟨a, p, r⟩ := h.right.right n n'
        ⟨R.mul c a, law.trans (law.mul_left c p) (law.symm (law.mul_assoc c a _)),
          law.trans (law.mul_left c r) (law.symm (law.mul_assoc c a _))⟩⟩⟩

private theorem tested_reflected (law : R.Laws) (hK : HasNumbering R.eqv q) (u : Vec A two) :
    Tested (Reflected R u) :=
  have hS := scalarEquivalence law
  have dec (a : A) := (HasNumbering.tested hS hK R.zero).or_not a
  have decNot (a : A) : Or (Not (R.eqv a R.zero)) (Not (Not (R.eqv a R.zero))) := match dec a with
    | .inl z => .inr (fun n => n z)
    | .inr n => .inl n
  have test (i : FiniteIndex two) (b : A) : Tested (fun v : Vec A two => R.eqv (v i) b) :=
    Tested.comp (HasNumbering.tested hS hK b) (fun v : Vec A two => v i)
  (Tested.imp (Tested.const (dec (fst u))) (test (.succ .zero) R.zero)).and
    ((Tested.imp (Tested.const (dec (snd u))) (test .zero R.zero)).and
      (Tested.imp (Tested.const (decNot (fst u))) (Tested.imp (Tested.const (decNot (snd u)))
        (Tested.exists_of_numbering hS hK (Q := fun v a => And (R.eqv (fst v) (R.mul a (fst u)))
            (R.eqv (snd v) (R.mul a (R.neg (snd u)))))
          (fun _ _ _ e h => ⟨law.trans h.left (law.mul_right e _),
            law.trans h.right (law.mul_right e _)⟩)
          (fun a => (test .zero (R.mul a (fst u))).and
            (test (.succ .zero) (R.mul a (R.neg (snd u)))))))))

private theorem reflected_symm (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    {u v : Vec A two} (nu : Not (VecEq R u (zero R))) (nv : Not (VecEq R v (zero R)))
    (h : Reflected R u v) : Reflected R v u :=
  have dec (a : A) := (HasNumbering.tested (scalarEquivalence law) hK R.zero).or_not a
  match dec (fst u), dec (snd u) with
  | .inl z, .inl z' => False.elim (nu (vecEq_two z z'))
  | .inl z, .inr _ => ⟨fun s => False.elim (nv (vecEq_two s (h.left z))), fun _ => z,
      fun _ n => False.elim (n (h.left z))⟩
  | .inr _, .inl z => ⟨fun _ => z, fun s => False.elim (nv (vecEq_two (h.right.left z) s)),
      fun n => False.elim (n (h.right.left z))⟩
  | .inr n, .inr n' =>
    let ⟨a, p, r⟩ := h.right.right n n'
    have na : Not (R.eqv a R.zero) := fun z => nv (vecEq_two
      (law.trans p (law.trans (law.mul_right z _) (law.zero_mul _)))
      (law.trans r (law.trans (law.mul_right z _) (law.zero_mul _))))
    let ⟨b, hb⟩ := div.right a na
    have undo {x y : A} (e : R.eqv x (R.mul a y)) : R.eqv y (R.mul b x) :=
      law.symm (law.trans (law.mul_left b e) (law.inverse_mul_cancel hb y))
    have undo' : R.eqv (snd u) (R.mul b (R.neg (snd v))) :=
      law.symm_trans (law.neg_neg _) (law.trans (law.neg_congr (undo r))
        (law.symm (law.mul_neg b _)))
    have zero_of {x y : A} (e : R.eqv y (R.mul b x)) (z : R.eqv x R.zero) : R.eqv y R.zero :=
      law.trans e (law.trans (law.mul_left b z) (law.mul_zero b))
    ⟨fun z => False.elim (n (zero_of (undo p) z)),
      fun z => False.elim (n' (zero_of undo' (law.trans (law.neg_congr z) law.neg_zero))),
      fun _ _ => ⟨b, undo p, undo'⟩⟩

private theorem reflected_multiple (law : R.Laws) (div : R.IsDivision) {a : A} {u v : Vec A two}
    (nonzero : Not (VecEq R (smul R a u) (zero R))) (h : Reflected R u v) :
    Reflected R (smul R a u) v :=
  have na : Not (R.eqv a R.zero) := fun z => nonzero (fun i =>
    law.trans (law.mul_right z _) (law.zero_mul (u i)))
  let ⟨b, hb⟩ := div.right a na
  ⟨fun z => h.left (div.right_eq_zero_of_mul law na z),
    fun z => h.right.left (div.right_eq_zero_of_mul law na z), fun m m' =>
      let ⟨c, p, r⟩ := h.right.right
        (fun z => m (law.trans (law.mul_left a z) (law.mul_zero a)))
        (fun z => m' (law.trans (law.mul_left a z) (law.mul_zero a)))
      have insert (x : A) : R.eqv (R.mul c x) (R.mul (R.mul c b) (R.mul a x)) :=
        law.symm (law.trans (law.mul_assoc c b _) (law.mul_left c (law.inverse_mul_cancel hb x)))
      ⟨R.mul c b, law.trans p (insert _),
        law.trans r (law.trans (insert _) (law.mul_left _ (law.mul_neg a _)))⟩⟩

private theorem reflected_congr (law : R.Laws) {u u' v : Vec A two} (e : VecEq R u u')
    (h : Reflected R u v) : Reflected R u' v :=
  ⟨fun z => h.left (law.trans (e _) z), fun z => h.right.left (law.trans (e _) z), fun n n' =>
    let ⟨a, p, r⟩ := h.right.right (fun z => n (law.symm_trans (e _) z))
      (fun z => n' (law.symm_trans (e _) z))
    ⟨a, law.trans p (law.mul_left a (e _)),
      law.trans r (law.mul_left a (law.neg_congr (e _)))⟩⟩

private theorem reflected_apart (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    (odd : Not (R.eqv (R.add R.one R.one) R.zero)) {u : Vec A two} (h : Reflected R u u) :
    VecEq R u (zero R) :=
  have dec (a : A) := (HasNumbering.tested (scalarEquivalence law) hK R.zero).or_not a
  match dec (fst u), dec (snd u) with
  | .inl z, _ => vecEq_two z (h.left z)
  | _, .inl z => vecEq_two (h.right.left z) z
  | .inr n, .inr n' =>
    let ⟨a, p, r⟩ := h.right.right n n'
    have one : R.eqv a R.one := div.cancel_right law n
      (law.trans (law.symm p) (law.symm (law.one_mul _)))
    have opposite : R.eqv (snd u) (R.neg (snd u)) :=
      law.trans r (law.trans (law.mul_right one _) (law.one_mul _))
    False.elim (odd (div.eq_zero_of_mul law n' (law.trans (law.add_mul _ _ _)
      (law.trans (law.add_congr (law.one_mul _) (law.trans (law.one_mul _) opposite))
        (law.add_neg _)))))

private theorem reflected_partner (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    {u : Vec A two} (nu : Not (VecEq R u (zero R))) :
    Exists fun w => And (Not (VecEq R w (zero R))) (Reflected R u w) :=
  have dec (a : A) := (HasNumbering.tested (scalarEquivalence law) hK R.zero).or_not a
  match dec (fst u), dec (snd u) with
  | .inl z, .inl z' => False.elim (nu (vecEq_two z z'))
  | .inl z, .inr n => ⟨pair R.one R.zero, fun s => div.left (s .zero),
      fun _ => law.refl _, fun z' => False.elim (n z'), fun n => False.elim (n z)⟩
  | .inr n, .inl z => ⟨pair R.zero R.one, fun s => div.left (s (.succ .zero)),
      fun z' => False.elim (n z'), fun _ => law.refl _, fun _ n => False.elim (n z)⟩
  | .inr n, .inr n' => ⟨pair (fst u) (R.neg (snd u)), fun s => n (s .zero),
      fun z => False.elim (n z), fun z => False.elim (n' z), fun _ _ =>
        ⟨R.one, law.symm (law.one_mul _), law.symm (law.one_mul _)⟩⟩

private theorem reflected_line (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    {u v w : Vec A two} (nu : Not (VecEq R u (zero R))) (nw : Not (VecEq R w (zero R)))
    (hu : Reflected R w u) (hv : Reflected R w v) : Exists fun a => VecEq R v (smul R a u) :=
  have dec (a : A) := (HasNumbering.tested (scalarEquivalence law) hK R.zero).or_not a
  have scale {x y b : A} (hb : R.eqv (R.mul b x) R.one) : R.eqv y (R.mul (R.mul y b) x) :=
    law.symm (law.trans (law.mul_assoc _ b _) (law.trans (law.mul_left _ hb) (law.mul_one _)))
  have none {x y a : A} (hx : R.eqv x R.zero) (hy : R.eqv y R.zero) : R.eqv y (R.mul a x) :=
    law.trans hy (law.symm (law.trans (law.mul_left _ hx) (law.mul_zero _)))
  match dec (fst w), dec (snd w) with
  | .inl z, .inl z' => False.elim (nw (vecEq_two z z'))
  | .inl z, .inr _ =>
    let ⟨b, hb⟩ := div.right (fst u) (fun s => nu (vecEq_two s (hu.left z)))
    ⟨R.mul (fst v) b, vecEq_two (scale hb) (none (hu.left z) (hv.left z))⟩
  | .inr _, .inl z =>
    let ⟨b, hb⟩ := div.right (snd u) (fun s => nu (vecEq_two (hu.right.left z) s))
    ⟨R.mul (snd v) b, vecEq_two (none (hu.right.left z) (hv.right.left z)) (scale hb)⟩
  | .inr n, .inr n' =>
    let ⟨a, p, r⟩ := hu.right.right n n'
    let ⟨c, p', r'⟩ := hv.right.right n n'
    let ⟨b, hb⟩ := div.right a (fun s => nu (vecEq_two
      (law.trans p (law.trans (law.mul_right s _) (law.zero_mul _)))
      (law.trans r (law.trans (law.mul_right s _) (law.zero_mul _)))))
    have move {x y t : A} (e : R.eqv x (R.mul a t)) (g : R.eqv y (R.mul c t)) :
        R.eqv y (R.mul (R.mul c b) x) :=
      law.trans g (law.symm (law.trans (law.mul_assoc c b x) (law.mul_left c
        (law.trans (law.mul_left b e) (law.inverse_mul_cancel hb t)))))
    ⟨R.mul c b, vecEq_two (move p p') (move r r')⟩

/-- **If two is not zero, the lines of the plane can be paired without a fixed line.** -/
theorem isPairing_reflected (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    (odd : Not (R.eqv (R.add R.one R.one) R.zero)) : IsPairing R (Reflected R) :=
  have hV := vecEquivalence (d := two) law
  ⟨linear_reflected law, tested_reflected law hK, fun _ _ _ e h => reflected_congr law e h,
    fun _ _ _ n h => reflected_multiple law div n h, fun _ _ nu nv h =>
      reflected_symm law div hK nu nv h, fun _ h => reflected_apart law div hK odd h,
    fun U _ hu nu =>
      match HasCount.exists_or_forall hV (hasCard_vectors law hK two)
          (Q := fun v => Not (U.Has v)) (S := U.Has) U.linear.left
          (fun v _ => match U.has_or_not v with
            | .inl h => .inr h
            | .inr n => .inl n) with
      | .inr all => .inl (fun v => all v True.intro)
      | .inl ⟨_, _, missed⟩ =>
        let ⟨w, nw, t⟩ := reflected_partner law div hK nu
        .inr ⟨isSpan_of_proper law div hK hu nu missed, w, ⟨nw, t⟩,
          fun _ hv => reflected_line law div hK nu nw (reflected_symm law div hK nu nw t) hv,
          spans_plane law div hK nu (fun ⟨_, e⟩ => nw (reflected_apart law div hK odd
            (reflected_congr law (hV.symm e)
              (reflected_multiple law div (fun z => nw (hV.trans e z)) t))))⟩⟩

end Omega.FiniteGeometry

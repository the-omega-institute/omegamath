/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.Cochain.Octahedron

/-!
Omega original.

Binary edge labellings of the octahedron with two antipodal faces removed. A
labelling with zero curl on the six kept faces is a gradient exactly when a great
circle is even. If it is odd, a gradient takes the labelling to three crossed
edges joining the two holes. Hence no maps between labellings contract this
annulus in degree one.
-/

noncomputable section

@[expose] public section

namespace Omega.BinaryCochain

/-- The curl is zero on the six faces other than `(x, y, z)` and its antipode. -/
def ClosedOff (x y z : Bool) (f : Edge Bool Bool Bool) : Prop :=
  ∀ a b c, Not (Antipodal x y z a b c) → Eq (d1 f a b c) .false

private theorem not_self (x : Bool) : Not (Eq x.not x) :=
  Bool.rec (motive := fun x => Not (Eq x.not x))
    (fun h => Bool.ne_false_of_eq_true rfl h) (fun h => Bool.ne_false_of_eq_true rfl h.symm) x

private theorem antipodal_or (x y z a b c : Bool) :
    Or (Antipodal x y z a b c) (Not (Antipodal x y z a b c)) :=
  have value : ∀ v, Or (Eq v Bool.true) (Eq v .false) :=
    fun v => Bool.rec (Or.inr rfl) (Or.inl rfl) v
  (value (d1 (crossing x y z) a b c)).elim
    (fun h => Or.inl ((d1_crossing x y z a b c).mp h))
    (fun h => Or.inr (fun pair =>
      Bool.ne_false_of_eq_true ((d1_crossing x y z a b c).mpr pair) h))

/-- When the curl is zero off an antipodal pair of faces, its value at either face of the
pair and the parities of the three great circles are the same bit. -/
theorem hole_values {x y z : Bool} {f : Edge Bool Bool Bool} (closed : ClosedOff x y z f) :
    And (Eq (d1 f x y z) (parity2 f.ab))
      (And (Eq (d1 f x.not y.not z.not) (parity2 f.ab))
        (And (Eq (parity2 f.ac) (parity2 f.ab)) (Eq (parity2 f.bc) (parity2 f.ab)))) :=
  have face : Eq (d1 f x y z) (parity2 f.ab) :=
    (parity2_single (fun a b => d1 f a b z) x y (fun a b off => closed a b z (fun pair =>
      pair.elim (fun h => off (And.intro h.left h.right.left))
        (fun h => not_self z h.right.right.symm)))).symm.trans (circle_ab f z)
  And.intro face (And.intro
    ((parity2_single (fun a b => d1 f a b z.not) x.not y.not
      (fun a b off => closed a b z.not (fun pair =>
        pair.elim (fun h => not_self z h.right.right)
          (fun h => off (And.intro h.left h.right.left))))).symm.trans (circle_ab f z.not))
    (And.intro
      ((circle_ac f y).symm.trans ((parity2_single (fun a c => d1 f a y c) x z
        (fun a c off => closed a y c (fun pair =>
          pair.elim (fun h => off (And.intro h.left h.right.right))
            (fun h => not_self y h.right.left.symm)))).trans face))
      ((circle_bc f x).symm.trans ((parity2_single (fun b c => d1 f x b c) y z
        (fun b c off => closed x b c (fun pair =>
          pair.elim (fun h => off h.right)
            (fun h => not_self x h.left.symm)))).trans face))))

private theorem value_on_pair {x y z a b c : Bool} {f : Edge Bool Bool Bool}
    (closed : ClosedOff x y z f) (pair : Antipodal x y z a b c) :
    Eq (d1 f a b c) (parity2 f.ab) :=
  have congr : ∀ {p q r p' q' r' : Bool}, Eq p p' → Eq q q' → Eq r r' →
      Eq (d1 f p q r) (d1 f p' q' r') := fun hp hq hr =>
    (congrArg (fun p => d1 f p _ _) hp).trans
      ((congrArg (fun q => d1 f _ q _) hq).trans (congrArg (d1 f _ _) hr))
  pair.elim
    (fun h => (congr h.left h.right.left h.right.right).trans (hole_values closed).left)
    (fun h => (congr h.left h.right.left h.right.right).trans (hole_values closed).right.left)

/-- A labelling with zero curl on the six kept faces is a gradient exactly when the great
circle in the first two classes is even. -/
theorem gradient_iff_even_circle {x y z : Bool} {f : Edge Bool Bool Bool}
    (closed : ClosedOff x y z f) :
    Iff (Exists (fun g => Edge.Same f (d0 g))) (Eq (parity2 f.ab) .false) :=
  Iff.intro
    (fun gradient => (hole_values closed).left.symm.trans
      ((closed_iff_gradient .false .false .false f).mpr gradient x y z))
    (fun even => (closed_iff_gradient .false .false .false f).mp (fun a b c =>
      (antipodal_or x y z a b c).elim (fun pair => (value_on_pair closed pair).trans even)
        (closed a b c)))

/-- A labelling with zero curl on the six kept faces differs by a gradient from the three
crossed edges between the holes exactly when the great circle in the first two classes is
odd. -/
theorem crossing_iff_odd_circle {x y z : Bool} {f : Edge Bool Bool Bool}
    (closed : ClosedOff x y z f) :
    Iff (Exists (fun g => Edge.Same (f.add (d0 g)) (crossing x y z)))
      (Eq (parity2 f.ab) .true) :=
  Iff.intro
    (fun found => (circles_congr
      ((same_curl_iff .false .false .false f (crossing x y z)).mpr found)).left.trans
        (circles_crossing x y z).left)
    (fun odd => (antipodal_defects_iff x y z f).mp (fun a b c => Iff.intro
      (fun h => (antipodal_or x y z a b c).elim (fun pair => pair)
        (fun off => (Bool.ne_false_of_eq_true h (closed a b c off)).elim))
      (fun pair => (value_on_pair closed pair).trans odd)))

/-- The labellings with zero curl on the six kept faces are the gradients together with the
labellings that differ from the three crossed edges by a gradient. -/
theorem closedOff_iff (x y z : Bool) (f : Edge Bool Bool Bool) :
    Iff (ClosedOff x y z f) (Or (Exists (fun g => Edge.Same f (d0 g)))
      (Exists (fun g => Edge.Same (f.add (d0 g)) (crossing x y z)))) :=
  Iff.intro
    (fun closed =>
      have value : ∀ v, Or (Eq v Bool.false) (Eq v .true) :=
        fun v => Bool.rec (Or.inl rfl) (Or.inr rfl) v
      (value (parity2 f.ab)).elim
        (fun even => Or.inl ((gradient_iff_even_circle closed).mpr even))
        (fun odd => Or.inr ((crossing_iff_odd_circle closed).mpr odd)))
    (fun either => either.elim
      (fun gradient a b c _ => (closed_iff_gradient .false .false .false f).mpr gradient a b c)
      (fun found a b c off => Bool.eq_false_of_ne_true (fun h =>
        off (((antipodal_defects_iff x y z f).mpr found a b c).mp h))))

/-- A labelling with zero curl on the six kept faces and an odd great circle keeps weight at
least three after adding any gradient. -/
theorem three_le_of_odd_circle {x y z : Bool} {f : Edge Bool Bool Bool}
    (closed : ClosedOff x y z f) (odd : Eq (parity2 f.ab) .true)
    (g : Potential Bool Bool Bool) :
    Nat.le Nat.zero.succ.succ.succ (weight (f.add (d0 g))) :=
  have values := (hole_values closed).right.right
  three_le_of_odd_circles f odd (values.left.trans odd) (values.right.trans odd) g

/-! ## No contraction -/

private theorem crossing_not_shifted (x y z : Bool) (g : Potential Bool Bool Bool)
    (r : Edge Bool Bool Bool) (vanishes : Edge.Same r .zero) :
    Not (Edge.Same ((d0 g).add r) (crossing x y z)) :=
  fun same =>
    have gradient : ∀ a b, Eq (xor (g.a a) (g.b b)) ((crossing x y z).ab a b) :=
      fun a b => (congrArg (xor (xor (g.a a) (g.b b))) (vanishes.left a b)).symm.trans
        (same.left a b)
    Bool.ne_false_of_eq_true (circles_crossing x y z).left
      ((parity2_congr gradient).symm.trans
        ((parity2_xor (fun a _ => g.a a) (fun _ b => g.b b)).trans
          (xor_congr (parity2_columns g.a) (parity2_rows g.b))))

/-- On the octahedron with two antipodal faces removed there are no maps `h₁` and `h₂`, with
`h₂` zero on face labellings that vanish on the six kept faces, for which
`d₀ (h₁ e) + h₂ (d₁ e) = e` holds on every edge for every edge labelling `e`. -/
theorem no_contraction (x y z : Bool) :
    Not (Exists (fun h₁ : Edge Bool Bool Bool → Potential Bool Bool Bool =>
      Exists (fun h₂ : (Bool → Bool → Bool → Bool) → Edge Bool Bool Bool =>
        And (∀ F, (∀ a b c, Not (Antipodal x y z a b c) → Eq (F a b c) .false) →
            Edge.Same (h₂ F) .zero)
          (∀ e, Edge.Same ((d0 (h₁ e)).add (h₂ (d1 e))) e)))) :=
  fun found => found.elim (fun h₁ found => found.elim (fun h₂ laws =>
    crossing_not_shifted x y z (h₁ (crossing x y z)) (h₂ (d1 (crossing x y z)))
      (laws.left _ (fun a b c off => Bool.eq_false_of_ne_true (fun h =>
        off ((d1_crossing x y z a b c).mp h))))
      (laws.right (crossing x y z))))

/-! ## Numbered edges and faces -/

/-- Six bits, one on each kept face. Face `4a + 2b + c` is the face `(a, b, c)`, with 1 for
true. Faces 0 and 7 are removed. -/
structure BandFaces where
  face1 : Bool
  face2 : Bool
  face3 : Bool
  face4 : Bool
  face5 : Bool
  face6 : Bool

/-- The value false on each kept face. -/
def BandFaces.zero : BandFaces := ⟨.false, .false, .false, .false, .false, .false⟩

/-- The curl on the six kept faces. -/
def bandCurl (f : Edge Bool Bool Bool) : BandFaces :=
  ⟨d1 f .false .false .true, d1 f .false .true .false, d1 f .false .true .true,
    d1 f .true .false .false, d1 f .true .false .true, d1 f .true .true .false⟩

/-- The sum over the great circle of edges 0, 1, 2 and 3. They join the first two classes
at `(false, false)`, `(true, false)`, `(true, true)` and `(false, true)`. -/
def bandCircle (f : Edge Bool Bool Bool) : Bool :=
  xor (xor (xor (f.ab .false .false) (f.ab .true .false)) (f.ab .true .true))
    (f.ab .false .true)

/-- The labelling that is true exactly on edges 0, 11 and 6. Edge 0 joins `false` in the
first class to `false` in the second, edge 11 joins `false` in the first to `true` in the
third, and edge 6 joins `true` in the second to `true` in the third. -/
def bandCrossing : Edge Bool Bool Bool :=
  ⟨fun a b => Bool.and a.not b.not, fun a c => Bool.and a.not c, fun b c => Bool.and b c⟩

/-- The curl vanishes on the six numbered faces exactly when it vanishes off faces 0 and 7. -/
theorem bandCurl_eq_zero_iff (f : Edge Bool Bool Bool) :
    Iff (Eq (bandCurl f) .zero) (ClosedOff .true .true .true f) :=
  have no : Not (Eq Bool.true Bool.false) := fun h => Bool.ne_false_of_eq_true rfl h
  Iff.intro
    (fun h a b c => Bool.rec
      (motive := fun a => Not (Antipodal .true .true .true a b c) → Eq (d1 f a b c) .false)
      (Bool.rec (motive := fun b => Not (Antipodal .true .true .true .false b c) →
          Eq (d1 f .false b c) .false)
        (Bool.rec (motive := fun c => Not (Antipodal .true .true .true .false .false c) →
            Eq (d1 f .false .false c) .false)
          (fun off => (off (Or.inr (And.intro rfl (And.intro rfl rfl)))).elim)
          (fun _ => congrArg BandFaces.face1 h) c)
        (Bool.rec (motive := fun c => Not (Antipodal .true .true .true .false .true c) →
            Eq (d1 f .false .true c) .false)
          (fun _ => congrArg BandFaces.face2 h) (fun _ => congrArg BandFaces.face3 h) c) b)
      (Bool.rec (motive := fun b => Not (Antipodal .true .true .true .true b c) →
          Eq (d1 f .true b c) .false)
        (Bool.rec (motive := fun c => Not (Antipodal .true .true .true .true .false c) →
            Eq (d1 f .true .false c) .false)
          (fun _ => congrArg BandFaces.face4 h) (fun _ => congrArg BandFaces.face5 h) c)
        (Bool.rec (motive := fun c => Not (Antipodal .true .true .true .true .true c) →
            Eq (d1 f .true .true c) .false)
          (fun _ => congrArg BandFaces.face6 h)
          (fun off => (off (Or.inl (And.intro rfl (And.intro rfl rfl)))).elim) c) b) a)
    (fun closed =>
      have build : ∀ {p q r s t u p' q' r' s' t' u' : Bool}, Eq p p' → Eq q q' → Eq r r' →
          Eq s s' → Eq t t' → Eq u u' →
          Eq (BandFaces.mk p q r s t u) (BandFaces.mk p' q' r' s' t' u') :=
        fun hp hq hr hs ht hu =>
          (congrArg (fun p => BandFaces.mk p _ _ _ _ _) hp).trans
            ((congrArg (fun q => BandFaces.mk _ q _ _ _ _) hq).trans
              ((congrArg (fun r => BandFaces.mk _ _ r _ _ _) hr).trans
                ((congrArg (fun s => BandFaces.mk _ _ _ s _ _) hs).trans
                  ((congrArg (fun t => BandFaces.mk _ _ _ _ t _) ht).trans
                    (congrArg (BandFaces.mk _ _ _ _ _) hu)))))
      build
        (closed _ _ _ (fun h => h.elim (fun h => no h.left.symm)
          (fun h => no h.right.right)))
        (closed _ _ _ (fun h => h.elim (fun h => no h.left.symm)
          (fun h => no h.right.left)))
        (closed _ _ _ (fun h => h.elim (fun h => no h.left.symm)
          (fun h => no h.right.left)))
        (closed _ _ _ (fun h => h.elim (fun h => no h.right.left.symm)
          (fun h => no h.left)))
        (closed _ _ _ (fun h => h.elim (fun h => no h.right.left.symm)
          (fun h => no h.left)))
        (closed _ _ _ (fun h => h.elim (fun h => no h.right.right.symm)
          (fun h => no h.left))))

private theorem bandCircle_eq (f : Edge Bool Bool Bool) : Eq (bandCircle f) (parity2 f.ab) :=
  identity4 (fun p q r s => xor (xor (xor p r) s) q)
    (fun p q r s => xor (xor p q) (xor r s)) rfl
    (f.ab .false .false) (f.ab .false .true) (f.ab .true .false) (f.ab .true .true)

private theorem bandCrossing_same : Edge.Same (crossing .true .true .true) bandCrossing :=
  And.intro (identity2 (crossing .true .true .true).ab bandCrossing.ab rfl)
    (And.intro (identity2 (crossing .true .true .true).ac bandCrossing.ac rfl)
      (identity2 (crossing .true .true .true).bc bandCrossing.bc rfl))

/-- When the curl vanishes on faces 1 to 6, the labelling is a gradient exactly when its sum
over edges 0, 1, 2 and 3 is zero. -/
theorem band_gradient_iff {f : Edge Bool Bool Bool} (closed : Eq (bandCurl f) .zero) :
    Iff (Exists (fun g => Edge.Same f (d0 g))) (Eq (bandCircle f) .false) :=
  Eq.subst (motive := fun v => Iff (Exists (fun g => Edge.Same f (d0 g))) (Eq v .false))
    (bandCircle_eq f).symm
    (gradient_iff_even_circle ((bandCurl_eq_zero_iff f).mp closed))

/-- When the curl vanishes on faces 1 to 6, the labelling differs by a gradient from the
labelling on edges 0, 6 and 11 exactly when its sum over edges 0, 1, 2 and 3 is one. -/
theorem band_crossing_iff {f : Edge Bool Bool Bool} (closed : Eq (bandCurl f) .zero) :
    Iff (Exists (fun g => Edge.Same (f.add (d0 g)) bandCrossing)) (Eq (bandCircle f) .true) :=
  Eq.subst
    (motive := fun v => Iff (Exists (fun g => Edge.Same (f.add (d0 g)) bandCrossing))
      (Eq v .true))
    (bandCircle_eq f).symm
    ((Iff.intro
      (fun found => found.elim (fun g same =>
        Exists.intro g (same.trans bandCrossing_same.symm)))
      (fun found => found.elim (fun g same =>
        Exists.intro g (same.trans bandCrossing_same)))).trans
      (crossing_iff_odd_circle ((bandCurl_eq_zero_iff f).mp closed)))

/-- On the octahedron without faces 0 and 7 there are no maps `h₁` and `h₂` with `h₂ 0 = 0`
for which `d₀ (h₁ e) + h₂ (d₁ e) = e` holds on every edge for every edge labelling `e`. -/
theorem band_no_contraction :
    Not (Exists (fun h₁ : Edge Bool Bool Bool → Potential Bool Bool Bool =>
      Exists (fun h₂ : BandFaces → Edge Bool Bool Bool =>
        And (Edge.Same (h₂ .zero) .zero)
          (∀ e, Edge.Same ((d0 (h₁ e)).add (h₂ (bandCurl e))) e)))) :=
  fun found => found.elim (fun h₁ found => found.elim (fun h₂ laws =>
    crossing_not_shifted .true .true .true (h₁ bandCrossing) (h₂ .zero) laws.left
      ((laws.right bandCrossing).trans bandCrossing_same.symm)))

end Omega.BinaryCochain

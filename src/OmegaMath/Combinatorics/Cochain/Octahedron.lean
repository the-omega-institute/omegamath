/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.Cochain.Tripartite

/-!
Omega original.

Binary edge labellings of the octahedron, whose three pairs of opposite vertices
are the classes of a complete tripartite graph. The four edges that avoid one
pair form a great circle. Its parity is the total curl of either hemisphere, so
an antipodal pair of defects makes all three disjoint great circles odd and at
least three edges are true. An explicit three-edge path attains this bound.
-/

noncomputable section

@[expose] public section

namespace Omega.BinaryCochain

/-- The number of the twelve edges of the octahedron with value true. -/
def weight (f : Edge Bool Bool Bool) : Nat :=
  Nat.add (Nat.add (count2 f.ab) (count2 f.ac)) (count2 f.bc)

/-- The number of the eight faces of the octahedron with nonzero curl. -/
def defects (f : Edge Bool Bool Bool) : Nat := count3 (d1 f)

/-- Edge labellings that agree on every edge have the same weight. -/
theorem weight_congr {f h : Edge Bool Bool Bool} (same : Edge.Same f h) :
    Eq (weight f) (weight h) :=
  (congrArg (fun n => Nat.add n (count2 f.bc))
    ((congrArg (fun n => Nat.add n (count2 f.ac)) (count2_congr same.left)).trans
      (congrArg (Nat.add (count2 h.ab)) (count2_congr same.right.left)))).trans
    (congrArg (Nat.add (Nat.add (count2 h.ab) (count2 h.ac))) (count2_congr same.right.right))

/-! ## Great circles -/

/-- The parity of the great circle in the first two classes is the total curl of the four
faces at either vertex of the third class. -/
theorem circle_ab (f : Edge Bool Bool Bool) (c : Bool) :
    Eq (parity2 (fun a b => d1 f a b c)) (parity2 f.ab) :=
  (parity2_xor (fun a b => xor (f.ab a b) (f.ac a c)) (fun _ b => f.bc b c)).trans
    (xor_congr (b := parity2 f.ab) ((parity2_xor f.ab (fun a _ => f.ac a c)).trans
      (congrArg (xor (parity2 f.ab)) (parity2_columns (fun a => f.ac a c))))
      (parity2_rows (fun b => f.bc b c)))

/-- The parity of the great circle in the first and third classes is the total curl of the
four faces at either vertex of the second class. -/
theorem circle_ac (f : Edge Bool Bool Bool) (b : Bool) :
    Eq (parity2 (fun a c => d1 f a b c)) (parity2 f.ac) :=
  (parity2_xor (fun a c => xor (f.ab a b) (f.ac a c)) (fun _ c => f.bc b c)).trans
    (xor_congr (b := parity2 f.ac) ((parity2_xor (fun a _ => f.ab a b) f.ac).trans
      ((congrArg (fun x => xor x (parity2 f.ac)) (parity2_columns (fun a => f.ab a b))).trans
        (xor_comm .false (parity2 f.ac))))
      (parity2_rows (fun c => f.bc b c)))

/-- The parity of the great circle in the last two classes is the total curl of the four
faces at either vertex of the first class. -/
theorem circle_bc (f : Edge Bool Bool Bool) (a : Bool) :
    Eq (parity2 (fun b c => d1 f a b c)) (parity2 f.bc) :=
  (parity2_xor (fun b c => xor (f.ab a b) (f.ac a c)) f.bc).trans
    ((congrArg (fun x => xor x (parity2 f.bc))
      ((parity2_xor (fun b _ => f.ab a b) (fun _ c => f.ac a c)).trans
        (xor_congr (parity2_columns (f.ab a)) (parity2_rows (f.ac a))))).trans
      (xor_comm .false (parity2 f.bc)))

/-- The curl of an edge labelling of the octahedron has an even number of true faces. -/
theorem parity_curl (f : Edge Bool Bool Bool) : Eq (parity3 (d1 f)) .false :=
  (xor_congr (circle_bc f .false) (circle_bc f .true)).trans (xor_self (parity2 f.bc))

/-- Edge labellings with the same curl have the same parity on each great circle. -/
theorem circles_congr {f h : Edge Bool Bool Bool}
    (equal : ∀ a b c, Eq (d1 f a b c) (d1 h a b c)) :
    And (Eq (parity2 f.ab) (parity2 h.ab))
      (And (Eq (parity2 f.ac) (parity2 h.ac)) (Eq (parity2 f.bc) (parity2 h.bc))) :=
  And.intro
    ((circle_ab f .false).symm.trans
      ((parity2_congr (fun a b => equal a b .false)).trans (circle_ab h .false)))
    (And.intro
      ((circle_ac f .false).symm.trans
        ((parity2_congr (fun a c => equal a .false c)).trans (circle_ac h .false)))
      ((circle_bc f .false).symm.trans
        ((parity2_congr (equal .false)).trans (circle_bc h .false))))

/-- The number of odd great circles is at most the number of true edges, because the three
great circles are disjoint. -/
theorem odd_circles_le_weight (f : Edge Bool Bool Bool) :
    Nat.le (Nat.add (Nat.add (bit (parity2 f.ab)) (bit (parity2 f.ac))) (bit (parity2 f.bc)))
      (weight f) :=
  Nat.add_le_add (Nat.add_le_add (parity2_le_count2 f.ab) (parity2_le_count2 f.ac))
    (parity2_le_count2 f.bc)

/-- Adding a gradient never brings the weight below the number of odd great circles. -/
theorem odd_circles_le_repair (f : Edge Bool Bool Bool) (g : Potential Bool Bool Bool) :
    Nat.le (Nat.add (Nat.add (bit (parity2 f.ab)) (bit (parity2 f.ac))) (bit (parity2 f.bc)))
      (weight (f.add (d0 g))) :=
  have equal := circles_congr (d1_add_d0 f g)
  Eq.subst (motive := fun x => Nat.le
      (Nat.add (Nat.add (bit x) (bit (parity2 f.ac))) (bit (parity2 f.bc)))
      (weight (f.add (d0 g)))) equal.left
    (Eq.subst (motive := fun x => Nat.le
        (Nat.add (Nat.add (bit (parity2 (f.add (d0 g)).ab)) (bit x)) (bit (parity2 f.bc)))
        (weight (f.add (d0 g)))) equal.right.left
      (Eq.subst (motive := fun x => Nat.le
          (Nat.add (Nat.add (bit (parity2 (f.add (d0 g)).ab))
            (bit (parity2 (f.add (d0 g)).ac))) (bit x))
          (weight (f.add (d0 g)))) equal.right.right
        (odd_circles_le_weight (f.add (d0 g)))))

/-! ## An antipodal pair of faces -/

/-- The face `(a, b, c)` is the face `(x, y, z)` or its antipode. -/
def Antipodal (x y z a b c : Bool) : Prop :=
  Or (And (Eq a x) (And (Eq b y) (Eq c z)))
    (And (Eq a x.not) (And (Eq b y.not) (Eq c z.not)))

/-- The three edges crossed in turning the face `(x, y, z)` into its antipode, changing the
first, second and third vertex in this order. They join `y` to `z`, the opposite of `x` to
`z`, and the opposite of `x` to the opposite of `y`. -/
def crossing (x y z : Bool) : Edge Bool Bool Bool :=
  ⟨fun a b => Bool.and (xor a x) (xor b y), fun a c => Bool.and (xor a x) (xor c z).not,
    fun b c => Bool.and (xor b y).not (xor c z).not⟩

private def pattern (p q r : Bool) : Bool :=
  xor (xor (Bool.and p q) (Bool.and p r.not)) (Bool.and q.not r.not)

private theorem pattern_true (p q r : Bool) : Eq (pattern p q r) .true →
    Or (And (Eq p .false) (And (Eq q .false) (Eq r .false)))
      (And (Eq p .true) (And (Eq q .true) (Eq r .true))) :=
  let P (p q r : Bool) : Prop := Eq (pattern p q r) .true →
    Or (And (Eq p .false) (And (Eq q .false) (Eq r .false)))
      (And (Eq p .true) (And (Eq q .true) (Eq r .true)))
  Bool.rec (motive := fun p => P p q r)
    (Bool.rec (motive := fun q => P .false q r)
      (Bool.rec (motive := P .false .false)
        (fun _ => Or.inl (And.intro rfl (And.intro rfl rfl)))
        (fun h => (Bool.ne_false_of_eq_true h rfl).elim) r)
      (Bool.rec (motive := P .false .true)
        (fun h => (Bool.ne_false_of_eq_true h rfl).elim)
        (fun h => (Bool.ne_false_of_eq_true h rfl).elim) r) q)
    (Bool.rec (motive := fun q => P .true q r)
      (Bool.rec (motive := P .true .false)
        (fun h => (Bool.ne_false_of_eq_true h rfl).elim)
        (fun h => (Bool.ne_false_of_eq_true h rfl).elim) r)
      (Bool.rec (motive := P .true .true)
        (fun h => (Bool.ne_false_of_eq_true h rfl).elim)
        (fun _ => Or.inr (And.intro rfl (And.intro rfl rfl))) r) q) p

private theorem pattern_congr {p q r p' q' r' : Bool} (hp : Eq p p') (hq : Eq q q')
    (hr : Eq r r') : Eq (pattern p q r) (pattern p' q' r') :=
  (congrArg (fun p => pattern p q r) hp).trans
    ((congrArg (fun q => pattern p' q r) hq).trans (congrArg (pattern p' q') hr))

/-- The three crossed edges have nonzero curl exactly at the two antipodal faces. -/
theorem d1_crossing (x y z a b c : Bool) :
    Iff (Eq (d1 (crossing x y z) a b c) .true) (Antipodal x y z a b c) :=
  Iff.intro
    (fun h => (pattern_true (xor a x) (xor b y) (xor c z) h).elim
      (fun equal => Or.inl (And.intro ((xor_eq_false_iff _ _).mp equal.left)
        (And.intro ((xor_eq_false_iff _ _).mp equal.right.left)
          ((xor_eq_false_iff _ _).mp equal.right.right))))
      (fun equal => Or.inr (And.intro ((xor_eq_true_iff _ _).mp equal.left)
        (And.intro ((xor_eq_true_iff _ _).mp equal.right.left)
          ((xor_eq_true_iff _ _).mp equal.right.right)))))
    (fun h => h.elim
      (fun equal => pattern_congr ((xor_eq_false_iff a x).mpr equal.left)
        ((xor_eq_false_iff b y).mpr equal.right.left)
        ((xor_eq_false_iff c z).mpr equal.right.right))
      (fun equal => pattern_congr ((xor_eq_true_iff _ _).mpr equal.left)
        ((xor_eq_true_iff _ _).mpr equal.right.left) ((xor_eq_true_iff _ _).mpr equal.right.right)))

private theorem agree_iff (a x : Bool) : Iff (Eq (xor a x).not .true) (Eq a x) :=
  have twice : Eq (xor a x).not.not (xor a x) :=
    identity1 (fun p => p.not.not) (fun p => p) rfl (xor a x)
  Iff.intro (fun h => (xor_eq_false_iff a x).mp (twice.symm.trans (congrArg Bool.not h)))
    (fun h => congrArg Bool.not ((xor_eq_false_iff a x).mpr h))

private theorem both_iff {p q : Bool} {P Q : Prop} (hp : Iff (Eq p .true) P)
    (hq : Iff (Eq q .true) Q) : Iff (Eq (Bool.and p q) .true) (And P Q) :=
  Iff.intro
    (fun h => (fun split => And.intro (hp.mp (And.left split)) (hq.mp (And.right split)))
      ((and_eq_true_iff p q).mp h))
    (fun h => (and_eq_true_iff p q).mpr (And.intro (hp.mpr h.left) (hq.mpr h.right)))

/-- One edge of each great circle is crossed: the opposites of `x` and `y`, the opposite of
`x` with `z`, and `y` with `z`. -/
theorem crossing_support (x y z : Bool) :
    And (∀ a b, Iff (Eq ((crossing x y z).ab a b) .true) (And (Eq a x.not) (Eq b y.not)))
      (And (∀ a c, Iff (Eq ((crossing x y z).ac a c) .true) (And (Eq a x.not) (Eq c z)))
        (∀ b c, Iff (Eq ((crossing x y z).bc b c) .true) (And (Eq b y) (Eq c z)))) :=
  And.intro (fun a b => both_iff (xor_eq_true_iff a x) (xor_eq_true_iff b y))
    (And.intro (fun a c => both_iff (xor_eq_true_iff a x) (agree_iff c z))
      (fun b c => both_iff (agree_iff b y) (agree_iff c z)))

/-- All three great circles are odd for the crossed edges. -/
theorem circles_crossing (x y z : Bool) :
    And (Eq (parity2 (crossing x y z).ab) .true)
      (And (Eq (parity2 (crossing x y z).ac) .true)
        (Eq (parity2 (crossing x y z).bc) .true)) :=
  And.intro (identity2 (fun x y => parity2 (crossing x y .false).ab) (fun _ _ => .true) rfl x y)
    (And.intro
      (identity2 (fun x z => parity2 (crossing x .false z).ac) (fun _ _ => .true) rfl x z)
      (identity2 (fun y z => parity2 (crossing .false y z).bc) (fun _ _ => .true) rfl y z))

/-- Exactly three edges are crossed. -/
theorem weight_crossing (x y z : Bool) :
    Eq (weight (crossing x y z)) Nat.zero.succ.succ.succ :=
  Bool.rec (motive := fun x => Eq (weight (crossing x y z)) Nat.zero.succ.succ.succ)
    (Bool.rec (motive := fun y => Eq (weight (crossing .false y z)) Nat.zero.succ.succ.succ)
      (Bool.rec rfl rfl z) (Bool.rec rfl rfl z) y)
    (Bool.rec (motive := fun y => Eq (weight (crossing .true y z)) Nat.zero.succ.succ.succ)
      (Bool.rec rfl rfl z) (Bool.rec rfl rfl z) y) x

/-- The crossed edges have exactly two defects. -/
theorem defects_crossing (x y z : Bool) :
    Eq (defects (crossing x y z)) Nat.zero.succ.succ :=
  Bool.rec (motive := fun x => Eq (defects (crossing x y z)) Nat.zero.succ.succ)
    (Bool.rec (motive := fun y => Eq (defects (crossing .false y z)) Nat.zero.succ.succ)
      (Bool.rec rfl rfl z) (Bool.rec rfl rfl z) y)
    (Bool.rec (motive := fun y => Eq (defects (crossing .true y z)) Nat.zero.succ.succ)
      (Bool.rec rfl rfl z) (Bool.rec rfl rfl z) y) x

/-- An edge labelling has nonzero curl exactly at a face and its antipode if and only if a
gradient takes it to the three crossed edges. -/
theorem antipodal_defects_iff (x y z : Bool) (f : Edge Bool Bool Bool) :
    Iff (∀ a b c, Iff (Eq (d1 f a b c) .true) (Antipodal x y z a b c))
      (Exists (fun g => Edge.Same (f.add (d0 g)) (crossing x y z))) :=
  Iff.intro
    (fun h => (same_curl_iff .false .false .false f (crossing x y z)).mp (fun a b c =>
      eq_of_true_iff _ _ ((h a b c).trans (d1_crossing x y z a b c).symm)))
    (fun found a b c => Eq.subst
      (motive := fun v => Iff (Eq v .true) (Antipodal x y z a b c))
      ((same_curl_iff .false .false .false f (crossing x y z)).mpr found a b c).symm
      (d1_crossing x y z a b c))

/-- If all three great circles are odd, no gradient brings the weight below three. -/
theorem three_le_of_odd_circles (f : Edge Bool Bool Bool) (hab : Eq (parity2 f.ab) .true)
    (hac : Eq (parity2 f.ac) .true) (hbc : Eq (parity2 f.bc) .true)
    (g : Potential Bool Bool Bool) :
    Nat.le Nat.zero.succ.succ.succ (weight (f.add (d0 g))) :=
  have equal : Eq (Nat.add (Nat.add (bit (parity2 f.ab)) (bit (parity2 f.ac)))
      (bit (parity2 f.bc))) Nat.zero.succ.succ.succ :=
    (congrArg (fun v => Nat.add (Nat.add (bit v) (bit (parity2 f.ac))) (bit (parity2 f.bc)))
      hab).trans
      ((congrArg (fun v => Nat.add (Nat.add (bit .true) (bit v)) (bit (parity2 f.bc)))
        hac).trans
        (congrArg (fun v => Nat.add (Nat.add (bit .true) (bit .true)) (bit v)) hbc))
  Eq.subst (motive := fun n => Nat.le n (weight (f.add (d0 g)))) equal
    (odd_circles_le_repair f g)

/-- If the curl is nonzero exactly at a face and its antipode, the least weight reached by
adding gradients is three, and the three crossed edges attain it. -/
theorem antipodal_minimum (x y z : Bool) (f : Edge Bool Bool Bool)
    (h : ∀ a b c, Iff (Eq (d1 f a b c) .true) (Antipodal x y z a b c)) :
    And (Exists (fun g => And (Edge.Same (f.add (d0 g)) (crossing x y z))
        (Eq (weight (f.add (d0 g))) Nat.zero.succ.succ.succ)))
      (∀ g, Nat.le Nat.zero.succ.succ.succ (weight (f.add (d0 g)))) :=
  have odd := circles_congr (fun a b c =>
    eq_of_true_iff _ _ ((h a b c).trans (d1_crossing x y z a b c).symm))
  have crossed := circles_crossing x y z
  And.intro
    (((antipodal_defects_iff x y z f).mp h).elim (fun g same =>
      Exists.intro g (And.intro same ((weight_congr same).trans (weight_crossing x y z)))))
    (three_le_of_odd_circles f (odd.left.trans crossed.left)
      (odd.right.left.trans crossed.right.left) (odd.right.right.trans crossed.right.right))

end Omega.BinaryCochain

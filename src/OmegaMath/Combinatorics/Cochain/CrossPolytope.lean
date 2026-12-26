/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.Cochain.Quadripartite

/-!
Omega original.

Binary triangle labellings of the boundary of the four-dimensional cross-polytope,
which has 4 pairs of opposite vertices, 32 triangles and 16 tetrahedra. The
triangles that avoid one pair form an octahedron, and the four octahedra are
disjoint. An antipodal pair of defects makes all four odd, so at least four
triangles are true. The labelling along a monotone path attains this bound.
-/

noncomputable section

@[expose] public section

namespace Omega.BinaryCochain

/-- The number of the thirty-two triangles with value true. -/
def weight4 (F : Face4 Bool Bool Bool Bool) : Nat :=
  Nat.add (Nat.add (Nat.add (count3 F.abc) (count3 F.abd)) (count3 F.acd)) (count3 F.bcd)

/-- The number of the sixteen tetrahedra with nonzero sum. -/
def defects4 (F : Face4 Bool Bool Bool Bool) : Nat := count4 (d2 F)

/-- Triangle labellings that agree on every triangle have the same weight. -/
theorem weight4_congr {F H : Face4 Bool Bool Bool Bool} (same : Face4.Same F H) :
    Eq (weight4 F) (weight4 H) :=
  have congr : ∀ {k l m n k' l' m' n' : Nat}, Eq k k' → Eq l l' → Eq m m' → Eq n n' →
      Eq (Nat.add (Nat.add (Nat.add k l) m) n) (Nat.add (Nat.add (Nat.add k' l') m') n') :=
    fun hk hl hm hn => (congrArg (fun k => Nat.add (Nat.add (Nat.add k _) _) _) hk).trans
      ((congrArg (fun l => Nat.add (Nat.add (Nat.add _ l) _) _) hl).trans
        ((congrArg (fun m => Nat.add (Nat.add _ m) _) hm).trans (congrArg (Nat.add _) hn)))
  congr (count3_congr same.left) (count3_congr same.right.left)
    (count3_congr same.right.right.left) (count3_congr same.right.right.right)

/-! ## The four octahedra -/

private theorem parity3_four (p q r s : Bool → Bool → Bool → Bool) :
    Eq (parity3 (fun a b c => xor (xor (xor (p a b c) (q a b c)) (r a b c)) (s a b c)))
      (xor (xor (xor (parity3 p) (parity3 q)) (parity3 r)) (parity3 s)) :=
  (parity3_xor (fun a b c => xor (xor (p a b c) (q a b c)) (r a b c)) s).trans
    (congrArg (fun x => xor x (parity3 s))
      ((parity3_xor (fun a b c => xor (p a b c) (q a b c)) r).trans
        (congrArg (fun x => xor x (parity3 r)) (parity3_xor p q))))

/-- The parity of the octahedron on the first three classes is the total of the eight
tetrahedra at either vertex of the fourth class. -/
theorem octahedron_abc (F : Face4 Bool Bool Bool Bool) (d : Bool) :
    Eq (parity3 (fun a b c => d2 F a b c d)) (parity3 F.abc) :=
  (parity3_four F.abc (fun a b _ => F.abd a b d) (fun a _ c => F.acd a c d)
    (fun _ b c => F.bcd b c d)).trans
    (xor_congr (b := parity3 F.abc) (xor_congr (b := parity3 F.abc)
      (congrArg (xor (parity3 F.abc)) (parity3_ignores_third (fun a b => F.abd a b d)))
      (parity3_ignores_second (fun a c => F.acd a c d)))
      (parity3_ignores_first (fun b c => F.bcd b c d)))

/-- The parity of the octahedron on the first, second and fourth classes is the total of the
eight tetrahedra at either vertex of the third class. -/
theorem octahedron_abd (F : Face4 Bool Bool Bool Bool) (c : Bool) :
    Eq (parity3 (fun a b d => d2 F a b c d)) (parity3 F.abd) :=
  (parity3_four (fun a b _ => F.abc a b c) F.abd (fun a _ d => F.acd a c d)
    (fun _ b d => F.bcd b c d)).trans
    (xor_congr (b := parity3 F.abd) (xor_congr (b := parity3 F.abd)
      ((congrArg (fun x => xor x (parity3 F.abd))
        (parity3_ignores_third (fun a b => F.abc a b c))).trans (xor_false_left _))
      (parity3_ignores_second (fun a d => F.acd a c d)))
      (parity3_ignores_first (fun b d => F.bcd b c d)))

/-- The parity of the octahedron on the first, third and fourth classes is the total of the
eight tetrahedra at either vertex of the second class. -/
theorem octahedron_acd (F : Face4 Bool Bool Bool Bool) (b : Bool) :
    Eq (parity3 (fun a c d => d2 F a b c d)) (parity3 F.acd) :=
  (parity3_four (fun a c _ => F.abc a b c) (fun a _ d => F.abd a b d) F.acd
    (fun _ c d => F.bcd b c d)).trans
    (xor_congr (b := parity3 F.acd)
      ((congrArg (fun x => xor x (parity3 F.acd))
        (xor_congr (parity3_ignores_third (fun a c => F.abc a b c))
          (parity3_ignores_second (fun a d => F.abd a b d)))).trans (xor_false_left _))
      (parity3_ignores_first (fun c d => F.bcd b c d)))

/-- The parity of the octahedron on the last three classes is the total of the eight
tetrahedra at either vertex of the first class. -/
theorem octahedron_bcd (F : Face4 Bool Bool Bool Bool) (a : Bool) :
    Eq (parity3 (fun b c d => d2 F a b c d)) (parity3 F.bcd) :=
  (parity3_four (fun b c _ => F.abc a b c) (fun b _ d => F.abd a b d)
    (fun _ c d => F.acd a c d) F.bcd).trans
    ((congrArg (fun x => xor x (parity3 F.bcd))
      (xor_congr (xor_congr (parity3_ignores_third (fun b c => F.abc a b c))
        (parity3_ignores_second (fun b d => F.abd a b d)))
        (parity3_ignores_first (fun c d => F.acd a c d)))).trans (xor_false_left _))

/-- The number of tetrahedra with nonzero sum is even. -/
theorem parity_d2 (F : Face4 Bool Bool Bool Bool) : Eq (parity4 (d2 F)) .false :=
  (xor_congr (octahedron_bcd F .false) (octahedron_bcd F .true)).trans
    (xor_self (parity3 F.bcd))

/-- If the four disjoint octahedra all contain an odd number of true triangles, at least four
triangles are true. -/
theorem four_le_of_odd_octahedra (F : Face4 Bool Bool Bool Bool)
    (habc : Eq (parity3 F.abc) .true) (habd : Eq (parity3 F.abd) .true)
    (hacd : Eq (parity3 F.acd) .true) (hbcd : Eq (parity3 F.bcd) .true) :
    Nat.le Nat.zero.succ.succ.succ.succ (weight4 F) :=
  have one : ∀ u : Bool → Bool → Bool → Bool, Eq (parity3 u) .true →
      Nat.le Nat.zero.succ (count3 u) := fun u odd =>
    Eq.subst (motive := fun x => Nat.le (bit x) (count3 u)) odd (parity3_le_count3 u)
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (one _ habc) (one _ habd)) (one _ hacd))
    (one _ hbcd)

/-! ## An antipodal pair of tetrahedra -/

/-- The tetrahedron `(a, b, c, d)` is the tetrahedron `(x, y, z, t)` or its antipode. -/
def Antipodal4 (x y z t a b c d : Bool) : Prop :=
  Or (And (Eq a x) (And (Eq b y) (And (Eq c z) (Eq d t))))
    (And (Eq a x.not) (And (Eq b y.not) (And (Eq c z.not) (Eq d t.not))))

/-- The four triangles crossed in turning the tetrahedron `(x, y, z, t)` into its antipode,
changing its vertices one at a time in the order of the four classes. -/
def crossing4 (x y z t : Bool) : Face4 Bool Bool Bool Bool :=
  ⟨fun a b c => Bool.and (Bool.and (xor a x) (xor b y)) (xor c z),
    fun a b d => Bool.and (Bool.and (xor a x) (xor b y)) (xor d t).not,
    fun a c d => Bool.and (Bool.and (xor a x) (xor c z).not) (xor d t).not,
    fun b c d => Bool.and (Bool.and (xor b y).not (xor c z).not) (xor d t).not⟩

private def pattern4 (p q r s : Bool) : Bool :=
  xor (xor (xor (Bool.and (Bool.and p q) r) (Bool.and (Bool.and p q) s.not))
    (Bool.and (Bool.and p r.not) s.not)) (Bool.and (Bool.and q.not r.not) s.not)

private theorem pattern4_equal {p q r s : Bool} (h : Eq (pattern4 p q r s) .true) :
    And (Eq q p) (And (Eq r p) (Eq s p)) :=
  have extract : ∀ {x y z : Bool}, Eq (Bool.and x (xor y z)) .false → Eq x .true → Eq y z :=
    fun {_ y z} off on => (xor_eq_false_iff y z).mp
      ((congrArg (fun x => Bool.and x (xor y z)) on).symm.trans off)
  And.intro
    (extract (identity4 (fun p q r s => Bool.and (pattern4 p q r s) (xor q p))
      (fun _ _ _ _ => .false) rfl p q r s) h)
    (And.intro
      (extract (identity4 (fun p q r s => Bool.and (pattern4 p q r s) (xor r p))
        (fun _ _ _ _ => .false) rfl p q r s) h)
      (extract (identity4 (fun p q r s => Bool.and (pattern4 p q r s) (xor s p))
        (fun _ _ _ _ => .false) rfl p q r s) h))

private theorem pattern4_congr {p q r s p' q' r' s' : Bool} (hp : Eq p p') (hq : Eq q q')
    (hr : Eq r r') (hs : Eq s s') : Eq (pattern4 p q r s) (pattern4 p' q' r' s') :=
  (congrArg (fun p => pattern4 p q r s) hp).trans
    ((congrArg (fun q => pattern4 p' q r s) hq).trans
      ((congrArg (fun r => pattern4 p' q' r s) hr).trans (congrArg (pattern4 p' q' r') hs)))

/-- The four crossed triangles have nonzero sum exactly on the two antipodal tetrahedra. -/
theorem d2_crossing4 (x y z t a b c d : Bool) :
    Iff (Eq (d2 (crossing4 x y z t) a b c d) .true) (Antipodal4 x y z t a b c d) :=
  have value : ∀ v, Or (Eq v Bool.false) (Eq v .true) :=
    fun v => Bool.rec (Or.inl rfl) (Or.inr rfl) v
  Iff.intro
    (fun h =>
      have equal : And (Eq (xor b y) (xor a x))
          (And (Eq (xor c z) (xor a x)) (Eq (xor d t) (xor a x))) := pattern4_equal h
      (value (xor a x)).elim
        (fun off => Or.inl (And.intro ((xor_eq_false_iff a x).mp off)
          (And.intro ((xor_eq_false_iff b y).mp (equal.left.trans off))
            (And.intro ((xor_eq_false_iff c z).mp (equal.right.left.trans off))
              ((xor_eq_false_iff d t).mp (equal.right.right.trans off))))))
        (fun on => Or.inr (And.intro ((xor_eq_true_iff a x).mp on)
          (And.intro ((xor_eq_true_iff b y).mp (equal.left.trans on))
            (And.intro ((xor_eq_true_iff c z).mp (equal.right.left.trans on))
              ((xor_eq_true_iff d t).mp (equal.right.right.trans on)))))))
    (fun h => h.elim
      (fun equal => pattern4_congr ((xor_eq_false_iff a x).mpr equal.left)
        ((xor_eq_false_iff b y).mpr equal.right.left)
        ((xor_eq_false_iff c z).mpr equal.right.right.left)
        ((xor_eq_false_iff d t).mpr equal.right.right.right))
      (fun equal => pattern4_congr ((xor_eq_true_iff a x).mpr equal.left)
        ((xor_eq_true_iff b y).mpr equal.right.left)
        ((xor_eq_true_iff c z).mpr equal.right.right.left)
        ((xor_eq_true_iff d t).mpr equal.right.right.right)))

/-- Each of the four octahedra contains an odd number of crossed triangles. -/
theorem octahedra_crossing4 (x y z t : Bool) :
    And (Eq (parity3 (crossing4 x y z t).abc) .true)
      (And (Eq (parity3 (crossing4 x y z t).abd) .true)
        (And (Eq (parity3 (crossing4 x y z t).acd) .true)
          (Eq (parity3 (crossing4 x y z t).bcd) .true))) :=
  And.intro (identity3 (fun x y z => parity3 (crossing4 x y z .false).abc)
      (fun _ _ _ => .true) rfl x y z)
    (And.intro (identity3 (fun x y t => parity3 (crossing4 x y .false t).abd)
        (fun _ _ _ => .true) rfl x y t)
      (And.intro (identity3 (fun x z t => parity3 (crossing4 x .false z t).acd)
          (fun _ _ _ => .true) rfl x z t)
        (identity3 (fun y z t => parity3 (crossing4 .false y z t).bcd)
          (fun _ _ _ => .true) rfl y z t)))

/-- Exactly four triangles are crossed. -/
theorem weight4_crossing4 (x y z t : Bool) :
    Eq (weight4 (crossing4 x y z t)) Nat.zero.succ.succ.succ.succ :=
  Nat.eq_of_beq_eq_true (identity4
    (fun x y z t => Nat.beq (weight4 (crossing4 x y z t)) Nat.zero.succ.succ.succ.succ)
    (fun _ _ _ _ => .true) rfl x y z t)

/-- The crossed triangles have exactly two defects. -/
theorem defects4_crossing4 (x y z t : Bool) :
    Eq (defects4 (crossing4 x y z t)) Nat.zero.succ.succ :=
  Nat.eq_of_beq_eq_true (identity4
    (fun x y z t => Nat.beq (defects4 (crossing4 x y z t)) Nat.zero.succ.succ)
    (fun _ _ _ _ => .true) rfl x y z t)

/-- A triangle labelling has nonzero sum exactly on a tetrahedron and its antipode if and
only if a curl takes it to the four crossed triangles. -/
theorem antipodal_defects4_iff (x y z t : Bool) (F : Face4 Bool Bool Bool Bool) :
    Iff (∀ a b c d, Iff (Eq (d2 F a b c d) .true) (Antipodal4 x y z t a b c d))
      (Exists (fun e => Face4.Same (F.add (curl4 e)) (crossing4 x y z t))) :=
  Iff.intro
    (fun h => (same_d2_iff .false .false .false .false F (crossing4 x y z t)).mp
      (fun a b c d => eq_of_true_iff _ _
        ((h a b c d).trans (d2_crossing4 x y z t a b c d).symm)))
    (fun found a b c d => Eq.subst
      (motive := fun v => Iff (Eq v .true) (Antipodal4 x y z t a b c d))
      ((same_d2_iff .false .false .false .false F (crossing4 x y z t)).mpr
        found a b c d).symm
      (d2_crossing4 x y z t a b c d))

/-- If a triangle labelling has nonzero sum exactly on a tetrahedron and its antipode, the
least weight reached by adding curls is four, and the four crossed triangles attain it. -/
theorem antipodal_minimum4 (x y z t : Bool) (F : Face4 Bool Bool Bool Bool)
    (h : ∀ a b c d, Iff (Eq (d2 F a b c d) .true) (Antipodal4 x y z t a b c d)) :
    And (Exists (fun e => And (Face4.Same (F.add (curl4 e)) (crossing4 x y z t))
        (Eq (weight4 (F.add (curl4 e))) Nat.zero.succ.succ.succ.succ)))
      (∀ e, Nat.le Nat.zero.succ.succ.succ.succ (weight4 (F.add (curl4 e)))) :=
  And.intro
    (((antipodal_defects4_iff x y z t F).mp h).elim (fun e same =>
      Exists.intro e (And.intro same
        ((weight4_congr same).trans (weight4_crossing4 x y z t)))))
    (fun e =>
      have equal : ∀ a b c d, Eq (d2 (F.add (curl4 e)) a b c d)
          (d2 (crossing4 x y z t) a b c d) := fun a b c d =>
        (d2_add_curl4 F e a b c d).trans (eq_of_true_iff _ _
          ((h a b c d).trans (d2_crossing4 x y z t a b c d).symm))
      have odd := octahedra_crossing4 x y z t
      four_le_of_odd_octahedra (F.add (curl4 e))
        ((octahedron_abc _ .false).symm.trans
          ((parity3_congr (fun a b c => equal a b c .false)).trans
            ((octahedron_abc _ .false).trans odd.left)))
        ((octahedron_abd _ .false).symm.trans
          ((parity3_congr (fun a b d => equal a b .false d)).trans
            ((octahedron_abd _ .false).trans odd.right.left)))
        ((octahedron_acd _ .false).symm.trans
          ((parity3_congr (fun a c d => equal a .false c d)).trans
            ((octahedron_acd _ .false).trans odd.right.right.left)))
        ((octahedron_bcd _ .false).symm.trans
          ((parity3_congr (fun b c d => equal .false b c d)).trans
            ((octahedron_bcd _ .false).trans odd.right.right.right))))

/-- The monotone path labelling has weight four and two defects, at the tetrahedron
`(x, y, z, t)` and its antipode, and every curl leaves its weight at least four. -/
theorem monotone_path_sharp (x y z t : Bool) :
    And (Eq (weight4 (crossing4 x y z t)) Nat.zero.succ.succ.succ.succ)
      (And (Eq (defects4 (crossing4 x y z t)) Nat.zero.succ.succ)
        (And (∀ a b c d, Iff (Eq (d2 (crossing4 x y z t) a b c d) .true)
            (Antipodal4 x y z t a b c d))
          (∀ e, Nat.le Nat.zero.succ.succ.succ.succ
            (weight4 ((crossing4 x y z t).add (curl4 e)))))) :=
  And.intro (weight4_crossing4 x y z t) (And.intro (defects4_crossing4 x y z t)
    (And.intro (d2_crossing4 x y z t)
      (antipodal_minimum4 x y z t _ (d2_crossing4 x y z t)).right))

end Omega.BinaryCochain

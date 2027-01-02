/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import OmegaInit.Data.List.Pairwise
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Precedes
public import OmegaMath.Arithmetic.RootIsolation.RealRoots
public import OmegaMath.Arithmetic.RootIsolation.TotalMultiplicity

/-!
Omega original.

Lists of real numbers in strictly increasing order. Two such lists with the same numbers agree place
by place. As many real roots of a polynomial as its degree, in strictly increasing order, are all
its real roots, and they agree place by place with the computed list.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same coeff)
open FiniteRatio (Le Lt Equivalent zero one equivalent_refl equivalent_symm equivalent_trans
  lt_iff_not_le)
open RatioInterval (Inside)
open RatioInterval.Sequence (IsDyadic Overlap Precedes overlap_symm overlap_trans
  precedes_of_gap)

/-- The list `x 0, ..., x (k - 1)`. -/
def family (x : Nat → Nat → RatioInterval) (k : Nat) : List (Nat → RatioInterval) :=
  Nat.rec (motive := fun _ => (Nat → Nat → RatioInterval) → List (Nat → RatioInterval))
    (fun _ => List.nil) (fun _ rest x => List.cons (x Nat.zero) (rest (fun i => x i.succ))) k x

/-- The list `x 0, ..., x (k - 1)` has `k` members. -/
theorem length_family (k : Nat) : ∀ x, Eq (family x k).length k :=
  Nat.rec (motive := fun k => ∀ x, Eq (family x k).length k) (fun _ => rfl)
    (fun _ ih x => congrArg Nat.succ (ih (fun i => x i.succ))) k

/-- The members of the list `x 0, ..., x (k - 1)`. -/
theorem mem_family {y : Nat → RatioInterval} (k : Nat) : ∀ x, List.Mem y (family x k) →
    Exists (fun i => And (Nat.lt i k) (Eq y (x i))) :=
  Nat.rec (motive := fun k => ∀ x, List.Mem y (family x k) →
      Exists (fun i => And (Nat.lt i k) (Eq y (x i))))
    (fun _ m => False.elim (List.not_mem_nil m))
    (fun _ ih x m => (List.mem_cons.mp m).elim
      (fun e => Exists.intro Nat.zero (And.intro (Nat.succ_pos _) e))
      (fun m => (ih (fun i => x i.succ) m).elim (fun i hi =>
        Exists.intro i.succ (And.intro (Nat.succ_lt_succ hi.left) hi.right)))) k

/-- A family in which every member precedes the next one is a list in strictly increasing order. -/
theorem pairwise_family (k : Nat) : ∀ x : Nat → Nat → RatioInterval,
    (∀ i, Nat.lt i k → IsDyadic (x i)) →
    (∀ i : Nat, Nat.lt i.succ k → Precedes (x i) (x i.succ)) →
    List.Pairwise Precedes (family x k) :=
  Nat.rec (motive := fun k => ∀ x : Nat → Nat → RatioInterval,
      (∀ i, Nat.lt i k → IsDyadic (x i)) →
      (∀ i : Nat, Nat.lt i.succ k → Precedes (x i) (x i.succ)) →
      List.Pairwise Precedes (family x k))
    (fun _ _ _ => List.Pairwise.nil)
    (fun k ih x d o =>
      have first : ∀ i : Nat, Nat.lt i.succ k.succ → Precedes (x Nat.zero) (x i.succ) := fun i =>
        Nat.rec (motive := fun i => Nat.lt i.succ k.succ → Precedes (x Nat.zero) (x i.succ))
          (fun l => o Nat.zero l)
          (fun i ih l =>
            have l' : Nat.lt i.succ k.succ := Nat.lt_of_succ_lt l
            (ih l').trans (d Nat.zero (Nat.succ_pos k)).nested (d i.succ l').ordered
              (d i.succ l').nested (d i.succ.succ l).nested (o i.succ l)) i
      List.Pairwise.cons
        (fun _ m => (mem_family k (fun i => x i.succ) m).elim (fun i hi =>
          Eq.subst (motive := Precedes (x Nat.zero)) hi.right.symm
            (first i (Nat.succ_lt_succ hi.left))))
        (ih (fun i => x i.succ) (fun i l => d i.succ (Nat.succ_lt_succ l))
          (fun i l => o i.succ (Nat.succ_lt_succ l)))) k

/-- The two lists have the same length, and the real numbers at the same places are equal. -/
def SameNumbers (X Y : List (Nat → RatioInterval)) : Prop :=
  List.rec (motive := fun _ => List (Nat → RatioInterval) → Prop)
    (fun Y => List.casesOn (motive := fun _ => Prop) Y True (fun _ _ => False))
    (fun x _ rest Y => List.casesOn (motive := fun _ => Prop) Y False
      (fun y Y => And (Overlap x y) (rest Y))) X Y

/-- Two lists in strictly increasing order with the same real numbers agree place by place. -/
theorem sameNumbers_of_increasing (X : List (Nat → RatioInterval)) : ∀ Y,
    (∀ x, List.Mem x X → IsDyadic x) → (∀ y, List.Mem y Y → IsDyadic y) →
    List.Pairwise Precedes X → List.Pairwise Precedes Y →
    (∀ x, List.Mem x X → Exists (fun y => And (List.Mem y Y) (Overlap x y))) →
    (∀ y, List.Mem y Y → Exists (fun x => And (List.Mem x X) (Overlap y x))) → SameNumbers X Y :=
  List.rec (motive := fun X => ∀ Y,
      (∀ x, List.Mem x X → IsDyadic x) → (∀ y, List.Mem y Y → IsDyadic y) →
      List.Pairwise Precedes X → List.Pairwise Precedes Y →
      (∀ x, List.Mem x X → Exists (fun y => And (List.Mem y Y) (Overlap x y))) →
      (∀ y, List.Mem y Y → Exists (fun x => And (List.Mem x X) (Overlap y x))) → SameNumbers X Y)
    (fun Y => List.casesOn (motive := fun Y =>
        (∀ x, List.Mem x List.nil → IsDyadic x) → (∀ y, List.Mem y Y → IsDyadic y) →
        List.Pairwise Precedes List.nil → List.Pairwise Precedes Y →
        (∀ x, List.Mem x List.nil → Exists (fun y => And (List.Mem y Y) (Overlap x y))) →
        (∀ y, List.Mem y Y → Exists (fun x => And (List.Mem x List.nil) (Overlap y x))) →
        SameNumbers List.nil Y) Y (fun _ _ _ _ _ _ => True.intro)
      (fun y Y _ _ _ _ _ g => (g y (List.Mem.head Y)).elim
        (fun _ h => List.not_mem_nil h.left)))
    (fun x X ih Y => List.casesOn (motive := fun Y =>
        (∀ z, List.Mem z (List.cons x X) → IsDyadic z) → (∀ y, List.Mem y Y → IsDyadic y) →
        List.Pairwise Precedes (List.cons x X) → List.Pairwise Precedes Y →
        (∀ z, List.Mem z (List.cons x X) → Exists (fun y => And (List.Mem y Y) (Overlap z y))) →
        (∀ y, List.Mem y Y → Exists (fun z => And (List.Mem z (List.cons x X)) (Overlap y z))) →
        SameNumbers (List.cons x X) Y) Y
      (fun _ _ _ _ f _ => (f x (List.Mem.head X)).elim (fun _ h => List.not_mem_nil h.left))
      (fun y Y dX dY pX pY f g =>
        have hx := dX x (List.Mem.head X)
        have hy := dY y (List.Mem.head Y)
        have pX' := List.pairwise_cons.mp pX
        have pY' := List.pairwise_cons.mp pY
        have same : Overlap x y := (f x (List.Mem.head X)).elim (fun y' hy' =>
          (List.mem_cons.mp hy'.left).elim
            (fun e => Eq.subst (motive := Overlap x) e hy'.right)
            (fun my => (g y (List.Mem.head Y)).elim (fun x' hx' =>
              (List.mem_cons.mp hx'.left).elim
                (fun e => overlap_symm (Eq.subst (motive := Overlap y) e hx'.right))
                (fun mx =>
                  have dx' := dX x' hx'.left
                  have dy' := dY y' hy'.left
                  have moved : Precedes y' y := (pX'.left x' mx).congr hx.nested dy' dx'.nested hy
                    hy'.right (overlap_symm hx'.right)
                  False.elim (moved.asymm dy'.ordered dy'.nested hy.ordered hy.nested
                    (pY'.left y' my))))))
        And.intro same (ih Y (fun z m => dX z (List.Mem.tail x m))
          (fun z m => dY z (List.Mem.tail y m)) pX'.right pY'.right
          (fun z m => (f z (List.Mem.tail x m)).elim (fun y' h =>
            (List.mem_cons.mp h.left).elim
              (fun e => False.elim ((pX'.left z m).not_overlap (overlap_symm
                (overlap_trans (dX z (List.Mem.tail x m)).nested hy.rate hx.nested
                  (Eq.subst (motive := Overlap z) e h.right) (overlap_symm same)))))
              (fun my => Exists.intro y' (And.intro my h.right))))
          (fun z m => (g z (List.Mem.tail y m)).elim (fun x' h =>
            (List.mem_cons.mp h.left).elim
              (fun e => False.elim ((pY'.left z m).not_overlap (overlap_symm
                (overlap_trans (dY z (List.Mem.tail y m)).nested hx.rate hy.nested
                  (Eq.subst (motive := Overlap z) e h.right) same))))
              (fun mx => Exists.intro x' (And.intro mx h.right))))))) X

/-! ### As many roots as the degree -/

variable {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
include hp

/-- The real roots of the computed intervals are in strictly increasing order. -/
theorem pairwise_realRoots :
    List.Pairwise Precedes (List.map (realRoot p) (realRoots p hp)) :=
  have inside : ∀ I, List.Mem I (realRoots p hp) → ∀ k, Inside (realRoot p I k) I :=
    fun _ m => (realRoots_root_unique hp m).left.right
  List.Pairwise.rec (motive := fun L _ =>
      (∀ I, List.Mem I L → ∀ k, Inside (realRoot p I k) I) →
        List.Pairwise Precedes (List.map (realRoot p) L)) (fun _ => List.Pairwise.nil)
    (fun {I L} first _ ih inside => List.Pairwise.cons
      (fun _ m => (List.mem_map.mp m).elim (fun J hJ =>
        Eq.subst (motive := Precedes (realRoot p I)) hJ.right (Exists.intro Nat.zero
          (FiniteRatio.lt_of_le_of_lt (inside I (List.Mem.head L) Nat.zero).right
            (FiniteRatio.lt_of_lt_of_le (first J hJ.left)
              (inside J (List.Mem.tail I hJ.left) Nat.zero).left)))))
      (ih (fun J m => inside J (List.Mem.tail I m)))) (realRoots_ascending hp) inside

/-- Two real roots of a nonzero polynomial are equal, or one of them precedes the other. -/
theorem IsRoot.trichotomy {x y : Nat → RatioInterval} (hx : IsRoot p x) (hy : IsRoot p y) :
    Or (Overlap x y) (Or (Precedes x y) (Precedes y x)) :=
  have h := hx.overlap_or_rootGap hp hy
  h.right.elim Or.inl (fun g => Or.inr (g.elim
    (fun g => Or.inl (precedes_of_gap hx.isDyadic hy.isDyadic h.left g))
    (fun g => Or.inr (precedes_of_gap hy.isDyadic hx.isDyadic h.left g))))

/-- The number of different real roots of a nonzero polynomial is at most its degree. -/
theorem length_realRoots_le_degree : Nat.le (realRoots p hp).length (degree p) :=
  Nat.le_of_lt_succ (Eq.subst (motive := Nat.lt (realRoots p hp).length)
    (CoeffList.size_eq_succ_pred ratiosLaws fieldTest hp) (length_realRoots_lt_size hp).right)

omit hp in
/-- Numbers in strictly increasing order are different. -/
theorem distinct_of_increasing {X : List (Nat → RatioInterval)} (h : List.Pairwise Precedes X) :
    List.Pairwise (fun x y => Not (Overlap x y)) X :=
  List.Pairwise.imp (fun h => h.not_overlap) h

/-- **As many real roots as the degree.** If `X` is a list of real roots of `p` in strictly
increasing order and as long as the degree of `p`, then `X` contains all real roots of `p` and
agrees place by place with the computed list. -/
theorem sameNumbers_realRoots {X : List (Nat → RatioInterval)}
    (root : ∀ x, List.Mem x X → IsRoot p x) (order : List.Pairwise Precedes X)
    (all : Nat.le (degree p) X.length) :
    And (Eq (realRoots p hp).length (degree p))
      (SameNumbers X (List.map (realRoot p) (realRoots p hp))) :=
  let R := List.map (realRoot p) (realRoots p hp)
  have hR := isRootList_realRoots hp
  have short : Nat.le (realRoots p hp).length X.length :=
    Nat.le_trans (length_realRoots_le_degree hp) all
  have long : Nat.le X.length (realRoots p hp).length :=
    length_le_realRoots hp root (distinct_of_increasing order)
  have found : ∀ y, IsRoot p y → ∀ Z, (∀ x, List.Mem x Z → IsRoot p x) →
      Or (Exists (fun x => And (List.Mem x Z) (Overlap y x)))
        (∀ x, List.Mem x Z → Not (Overlap y x)) := fun y hy Z => List.rec
    (motive := fun Z => (∀ x, List.Mem x Z → IsRoot p x) →
      Or (Exists (fun x => And (List.Mem x Z) (Overlap y x)))
        (∀ x, List.Mem x Z → Not (Overlap y x)))
    (fun _ => Or.inr (fun _ m => False.elim (List.not_mem_nil m)))
    (fun x Z ih r => (ih (fun z m => r z (List.Mem.tail x m))).elim
      (fun h => h.elim (fun z hz => Or.inl (Exists.intro z
        (And.intro (List.Mem.tail x hz.left) hz.right))))
      (fun no => (hy.trichotomy hp (r x (List.Mem.head Z))).elim
        (fun o => Or.inl (Exists.intro x (And.intro (List.Mem.head Z) o)))
        (fun apart => Or.inr (fun z m => (List.mem_cons.mp m).elim
          (fun e => Eq.subst (motive := fun z => Not (Overlap y z)) e.symm
            (apart.elim (fun l => l.not_overlap)
              (fun l o => l.not_overlap (overlap_symm o))))
          (no z)))))  Z
  And.intro (Nat.le_antisymm (length_realRoots_le_degree hp) (Nat.le_trans all long))
    (sameNumbers_of_increasing X R (fun x m => (root x m).isDyadic)
      (fun y m => (hR.root y m).isDyadic) order (pairwise_realRoots hp)
      (fun x m => hR.complete x (root x m))
      (fun y m => (found y (hR.root y m) X root).elim (fun h => h) (fun no =>
        False.elim (Nat.lt_irrefl X.length (Nat.le_trans
          (length_le_realRoots hp (Y := List.cons y X)
            (fun z m' => (List.mem_cons.mp m').elim
              (fun e => Eq.subst (motive := IsRoot p) e.symm (hR.root y m)) (root z))
            (List.Pairwise.cons no (distinct_of_increasing order))) short)))))

end Omega.RatioPolynomial

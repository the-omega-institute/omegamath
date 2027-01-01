/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.SignAlternation
public import OmegaMath.Arithmetic.RootIsolation.SignAtRoot

/-!
Omega original.

The real roots of every nonzero polynomial `p` with rational coefficients, repeated roots allowed
and no intervals supplied. The list `realRoots p` is computed from the coefficients: it consists of
the isolating intervals of the separable part of `p`. The intervals lie strictly one after the
other, each contains exactly one real root of `p`, found by bisection, and every real root of `p`
equals the root of exactly one of them. Hence the length of the list is the number of different real
roots. It is at most the degree.

The strict change of sign across each interval belongs to the separable part of `p`, not to `p`. At
a root of even multiplicity `p` has the same sign on both sides: for `(x - 1)² (x + 2)` the interval
that contains the double root `1` has positive values of `p` at both endpoints.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same)
open FiniteRatio (Le Lt Equivalent zero)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)
open RatioInterval (Inside Ordered point)
open RatioInterval.Sequence (IsDyadic Overlap)

/-- The isolating intervals of the different real roots of a nonzero polynomial, in increasing
order. -/
def realRoots (p : List FiniteRatio) (hp : Not (Same ratios p List.nil)) : List RatioInterval :=
  isolate (separablePart p) (separation p hp)

/-- The real root of `p` in one of these intervals: bisection of the sign change of the separable
part, read at the dyadic rate. -/
def realRoot (p : List FiniteRatio) (I : RatioInterval) : Nat → RatioInterval :=
  rootIn (separablePart p) I

/-- An explicit positive number: two different real roots of `p` are at least this far apart. -/
def rootGap (p : List FiniteRatio) (hp : Not (Same ratios p List.nil)) : FiniteRatio :=
  (separation p hp).gap

variable {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
include hp

/-! ### The intervals -/

/-- The intervals are in increasing order, each strictly to the left of all later ones. -/
theorem realRoots_ascending : Ascending (realRoots p hp) :=
  isolate_ascending (separablePart p) (separation p hp)

/-- Each interval has its endpoints in strict order, lies between the two Cauchy bounds of the
separable part, and the separable part has opposite strict signs at its endpoints. The polynomial
`p` itself changes sign there exactly when the multiplicity of the root is odd. -/
theorem realRoots_change {I : RatioInterval} (m : List.Mem I (realRoots p hp)) :
    And (Inside I (symmetric (rootBound (separablePart p))))
      (And (Lt I.lower I.upper) (StrictSignChange (value (separablePart p)) I)) :=
  isolate_change (separation p hp) m

/-- Each interval contains exactly one real root of `p`: bisection gives a real root that stays
inside the interval, and every real root of `p` in the closed interval equals it. -/
theorem realRoots_root_unique {I : RatioInterval} (m : List.Mem I (realRoots p hp)) :
    And (And (IsRoot p (realRoot p I)) (∀ k, Inside (realRoot p I k) I))
      (∀ x, IsRoot p x → (∀ k, RatioInterval.Overlap (x k) I) → Overlap x (realRoot p I)) :=
  have h := isolate_root_unique (separation p hp) m
  And.intro (And.intro ((isRoot_separablePart_iff hp _).mp h.left.left) h.left.right)
    (fun x hx => h.right x ((isRoot_separablePart_iff hp x).mpr hx))

/-- Every real root of `p` equals the root of exactly one interval, and its enclosures lie strictly
inside that interval from some level on. -/
theorem IsRoot.exists_unique_realRoots {x : Nat → RatioInterval} (h : IsRoot p x) :
    Exists (fun I => And (List.Mem I (realRoots p hp)) (And (Exists (Enters x I))
      (And (Overlap x (realRoot p I))
        (∀ J, List.Mem J (realRoots p hp) → Overlap x (realRoot p J) → Eq J I)))) :=
  have hq := (isRoot_separablePart_iff hp x).mpr h
  (hq.enters (separation p hp)).elim (fun I hI =>
    (hq.exists_unique (separation p hp)).elim (fun _ hJ => hI.right.elim (fun N hN =>
      have r := (isolate_root_unique (separation p hp) hI.left).left
      have same : Overlap x (realRoot p I) := hq.overlap_of_strictlyMonotone
        (isolate_strictlyMonotone (separation p hp) hI.left) r.left
        (And.intro (hN N (Nat.le_refl N)).left.left (hN N (Nat.le_refl N)).right.left)
        (r.right Nat.zero)
      Exists.intro I (And.intro hI.left (And.intro hI.right (And.intro same
        (fun K m o => (hJ.right.right K m o).trans (hJ.right.right I hI.left same).symm)))))))

/-- **The real roots of a polynomial.** For every nonzero polynomial `p` with rational coefficients
the computed list `realRoots p` is in increasing order with each interval strictly to the left of
the next. For each interval `I` of the list the computed sequence `realRoot p I` is a real root of
`p`, stays inside `I`, and equals every real root of `p` in `I`. Every real root of `p` equals the
root of exactly one interval of the list. -/
theorem realRoots_spec :
    And (Ascending (realRoots p hp))
      (And (∀ I, List.Mem I (realRoots p hp) → And (Lt I.lower I.upper)
          (And (And (IsRoot p (realRoot p I)) (∀ k, Inside (realRoot p I k) I))
            (∀ x, IsRoot p x → (∀ k, RatioInterval.Overlap (x k) I) → Overlap x (realRoot p I))))
        (∀ x, IsRoot p x → Exists (fun I => And (List.Mem I (realRoots p hp))
          (And (Overlap x (realRoot p I))
            (∀ J, List.Mem J (realRoots p hp) → Overlap x (realRoot p J) → Eq J I))))) :=
  And.intro (realRoots_ascending hp) (And.intro
    (fun _ m => And.intro (realRoots_change hp m).right.left (realRoots_root_unique hp m))
    (fun _ h => (h.exists_unique_realRoots hp).elim (fun I hI =>
      Exists.intro I (And.intro hI.left hI.right.right))))

/-- The real roots of `p` are exactly the sequences at the dyadic rate that overlap the root of one
of the intervals. -/
theorem isRoot_iff_exists_realRoots {x : Nat → RatioInterval} (hx : IsDyadic x) :
    Iff (IsRoot p x)
      (Exists (fun I => And (List.Mem I (realRoots p hp)) (Overlap x (realRoot p I)))) :=
  (isRoot_separablePart_iff hp x).symm.trans (isRoot_iff_exists (separation p hp) hx)

/-- Two real roots of `p` are equal, or the second is at least the computed distance to the right of
the first, or at least that distance to its left. -/
theorem IsRoot.overlap_or_rootGap {x y : Nat → RatioInterval} (hx : IsRoot p x)
    (hy : IsRoot p y) : And (Lt FiniteRatio.zero (rootGap p hp)) (Or (Overlap x y)
      (Or (∀ k, Le ((x k).lower.add (rootGap p hp)) (y k).upper)
        (∀ k, Le ((y k).lower.add (rootGap p hp)) (x k).upper))) :=
  And.intro (separation p hp).gap_pos
    (((isRoot_separablePart_iff hp x).mpr hx).overlap_or_gap
      ((isRoot_separablePart_iff hp y).mpr hy) (separation p hp))

/-! ### The number of roots -/

/-- The roots of the intervals form a root list: they are real roots of `p`, no two of them are
equal, and every real root of `p` equals one of them. -/
theorem isRootList_realRoots : IsRootList p (List.map (realRoot p) (realRoots p hp)) :=
  have h := isRootList_isolatedRoots (separablePart p) (separation p hp)
  IsRootList.mk (fun x m => (isRoot_separablePart_iff hp x).mp (h.root x m)) h.distinct
    (fun x hx => h.complete x ((isRoot_separablePart_iff hp x).mpr hx))

/-- The length of `realRoots p` is the number of different real roots of `p`: every list that
contains each real root once, up to equality of real numbers, has this length. -/
theorem IsRootList.length_eq_realRoots {X : List (Nat → RatioInterval)} (h : IsRootList p X) :
    Eq X.length (realRoots p hp).length :=
  (h.length_eq (isRootList_realRoots hp)).trans (List.length_map _)

/-- A list of real roots of `p` no two of which are equal is at most as long as `realRoots p`. -/
theorem length_le_realRoots {Y : List (Nat → RatioInterval)} (root : ∀ x, List.Mem x Y → IsRoot p x)
    (distinct : List.Pairwise (fun x y => Not (Overlap x y)) Y) :
    Nat.le Y.length (realRoots p hp).length :=
  Eq.subst (motive := fun n => Nat.le Y.length n) (List.length_map _)
    ((isRootList_realRoots hp).length_le root distinct)

/-- The number of different real roots is at most the degree of the separable part, and hence at
most the degree of `p`. Sizes are degrees plus one. -/
theorem length_realRoots_lt_size : And (Nat.lt (realRoots p hp).length (size (separablePart p)))
    (Nat.lt (realRoots p hp).length (size p)) :=
  have l := length_isolate_lt_size (separablePart p) (separation p hp)
  And.intro l (Nat.le_trans l
    (FieldPolynomial.size_le_of_divides fieldTest rationalFieldLaws (separablePart_divides p) hp))

/-- A polynomial `a` vanishes at the root of an interval of `realRoots p` exactly when the greatest
common divisor of the separable part of `p` and `a` changes sign strictly between the two
endpoints. -/
theorem isRoot_realRoot_iff (a : List FiniteRatio) {I : RatioInterval}
    (m : List.Mem I (realRoots p hp)) :
    Iff (IsRoot a (realRoot p I)) (StrictSignChange (value (gcd (separablePart p) a)) I) :=
  isRoot_rootIn_iff (separation p hp) a m

/-! ### Rational roots -/

omit hp in
/-- A rational number, as a constant sequence, is a real root of `p` exactly when `p` is zero at
it. -/
theorem isRoot_point_iff {r : FiniteRatio} :
    Iff (IsRoot p (fun _ => point r)) (Equivalent (value p r) zero) :=
  Iff.intro
    (fun h =>
      have small := FiniteRatio.abs_le_iff.mp (le_zero_of_forall_pos (c := (value p r).abs)
        (fun ε hε => (h.vanishes ε hε).elim (fun N hN =>
          hN N (Nat.le_refl N) r (RatioInterval.mem_lower (point r)))))
      FiniteRatio.le_antisymm small.right
        (FiniteRatio.le_congr FiniteRatio.neg_zero (equivalent_refl _) small.left))
    (fun z => isRoot_of_small (RatioInterval.Sequence.isDyadic_const r) (fun _ hε N =>
      Exists.intro N (And.intro (Nat.le_refl N) (FiniteRatio.le_trans
        (FiniteRatio.le_of_equivalent (FiniteRatio.abs_zero z)) hε.left))))

/-- Every rational zero of `p` lies strictly inside exactly one interval of the list. -/
theorem exists_unique_of_value_eq_zero {r : FiniteRatio} (z : Equivalent (value p r) zero) :
    Exists (fun I => And (List.Mem I (realRoots p hp)) (And (And (Lt I.lower r) (Lt r I.upper))
      (∀ J, List.Mem J (realRoots p hp) → Le J.lower r → Le r J.upper → Eq J I))) :=
  ((isRoot_point_iff.mpr z).exists_unique_realRoots hp).elim (fun I hI =>
    hI.right.left.elim (fun N hN => Exists.intro I (And.intro hI.left (And.intro
      (hN N (Nat.le_refl N)) (fun J m l u => hI.right.right.right J m
        ((realRoots_root_unique hp m).right _ (isRoot_point_iff.mpr z)
          (fun _ => And.intro u l)))))))

end Omega.RatioPolynomial

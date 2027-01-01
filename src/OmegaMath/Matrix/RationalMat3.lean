/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.CubicRoots

/-!
Omega original.

Three by three matrices of exact ratios with their characteristic polynomial, and enclosures of
three eigenvalues from supplied isolating intervals. The matrix need not be symmetric: the supplied
intervals already prescribe three sign changes with strict gaps. This module does not search for
them and has no case of repeated roots; `OmegaMath.Arithmetic.RootIsolation.Cubic` computes them
whenever the three eigenvalues are real and distinct. Interval evaluation containing zero is an
enclosure. Separately, every rational zero belongs to one of the three intervals at
every choice of bisection levels.
-/

noncomputable section

@[expose] public section

namespace Omega

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one natDiv dyadic twoPow)
open RatioPolynomial (value)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Ordered Overlap point Rises Inside)
open RatioInterval.Cubic (monic value_eq Triple)
open RatioInterval.Sequence (IsDyadic sample shift)

/-- A matrix of exact ratios with rows `(a, b, c)`, `(d, e, f)` and `(g, h, i)`. -/
structure RationalMat3 where
  a : FiniteRatio
  b : FiniteRatio
  c : FiniteRatio
  d : FiniteRatio
  e : FiniteRatio
  f : FiniteRatio
  g : FiniteRatio
  h : FiniteRatio
  i : FiniteRatio

namespace RationalMat3

/-- The sum of the diagonal entries. -/
def trace (A : RationalMat3) : FiniteRatio := (A.a.add A.e).add A.i

/-- The sum of the three principal two by two minors. -/
def minors (A : RationalMat3) : FiniteRatio :=
  (((A.a.mul A.e).sub (A.b.mul A.d)).add ((A.a.mul A.i).sub (A.c.mul A.g))).add
    ((A.e.mul A.i).sub (A.f.mul A.h))

/-- The determinant, expanded along the first row. -/
def det (A : RationalMat3) : FiniteRatio :=
  ((A.a.mul ((A.e.mul A.i).sub (A.f.mul A.h))).sub
    (A.b.mul ((A.d.mul A.i).sub (A.f.mul A.g)))).add
    (A.c.mul ((A.d.mul A.h).sub (A.e.mul A.g)))

/-- The matrix `x 1 - A`. -/
def shifted (A : RationalMat3) (x : FiniteRatio) : RationalMat3 :=
  ⟨x.sub A.a, A.b.neg, A.c.neg, A.d.neg, x.sub A.e, A.f.neg, A.g.neg, A.h.neg, x.sub A.i⟩

/-- The coefficients of the characteristic polynomial, constant coefficient first. -/
def characteristic (A : RationalMat3) : List FiniteRatio := monic A.trace A.minors A.det

private def e8 : Expr :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

private def e9 : Expr :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

/-- The value of the characteristic polynomial at `x` is the determinant of `x 1 - A`. -/
theorem det_shifted (A : RationalMat3) (x : FiniteRatio) :
    Equivalent (A.shifted x).det (value A.characteristic x) :=
  equivalent_trans
    (prove rationalRing rationalRingLaws
      (.cons A.a (.cons A.b (.cons A.c (.cons A.d (.cons A.e (.cons A.f (.cons A.g (.cons A.h
        (.cons A.i (.cons x (Variables.nil rationalRing)))))))))))
      (.add (.sub
        (.mul (.sub e9 e0) (.sub (.mul (.sub e9 e4) (.sub e9 e8)) (.mul (.neg e5) (.neg e7))))
        (.mul (.neg e1) (.sub (.mul (.neg e3) (.sub e9 e8)) (.mul (.neg e5) (.neg e6)))))
        (.mul (.neg e2) (.sub (.mul (.neg e3) (.neg e7)) (.mul (.sub e9 e4) (.neg e6)))))
      (.add
        (.sub (.mul (.mul e9 e9) e9) (.mul (.add (.add e0 e4) e8) (.mul e9 e9)))
        (.sub
          (.mul (.add (.add (.sub (.mul e0 e4) (.mul e1 e3)) (.sub (.mul e0 e8) (.mul e2 e6)))
            (.sub (.mul e4 e8) (.mul e5 e7))) e9)
          (.add (.sub (.mul e0 (.sub (.mul e4 e8) (.mul e5 e7)))
            (.mul e1 (.sub (.mul e3 e8) (.mul e5 e6))))
            (.mul e2 (.sub (.mul e3 e7) (.mul e4 e6)))))) rfl)
    (equivalent_symm (value_eq A.trace A.minors A.det x))

/-- Three ordered intervals, strictly one after the other, across which the characteristic
polynomial rises, falls and rises through zero. -/
abbrev Isolates (A : RationalMat3) (I J K : RatioInterval) : Prop :=
  Triple A.trace A.minors A.det I J K

/-- The bisection of an interval across which the characteristic polynomial rises. -/
def risingEigenvalue (A : RationalMat3) : RatioInterval → Nat → RatioInterval :=
  RatioInterval.Sequence.bisect (value A.characteristic)

/-- The bisection of an interval across which the characteristic polynomial falls. -/
def fallingEigenvalue (A : RationalMat3) : RatioInterval → Nat → RatioInterval :=
  RatioInterval.Sequence.bisect (fun x => (value A.characteristic x).neg)

/-- For supplied isolating intervals, the three bisections isolate at every triple of levels; their
sum meets the trace and their product meets the determinant. -/
theorem trace_det_overlap {A : RationalMat3} {I J K : RatioInterval} (h : A.Isolates I J K)
    (i j k : Nat) :
    let R := A.risingEigenvalue I i
    let S := A.fallingEigenvalue J j
    let T := A.risingEigenvalue K k
    And (A.Isolates R S T) (And (Overlap ((R.add S).add T) (point A.trace))
      (Overlap ((R.mul S).mul T) (point A.det))) :=
  have t := h.bisect i j k
  And.intro t (And.intro t.overlap_add t.overlap_mul)

/-- For supplied isolating intervals, at every triple of levels the sum of the pairwise products of
the three bisections meets the sum of the principal two by two minors. -/
theorem minors_overlap {A : RationalMat3} {I J K : RatioInterval} (h : A.Isolates I J K)
    (i j k : Nat) :
    let R := A.risingEigenvalue I i
    let S := A.fallingEigenvalue J j
    let T := A.risingEigenvalue K k
    Overlap (((R.mul S).add (R.mul T)).add (S.mul T)) (point A.minors) :=
  (h.bisect i j k).overlap_pairs

/-- For supplied isolating intervals, each of the three bisections encloses an eigenvalue in this
sense: at every level the interval value of the characteristic polynomial contains zero. -/
theorem zero_mem_characteristic {A : RationalMat3} {I J K : RatioInterval}
    (h : A.Isolates I J K) (i j k : Nat) :
    let χ := RatioPolynomial.horner A.characteristic
    And (RatioInterval.Mem zero (χ (A.risingEigenvalue I i)))
      (And (RatioInterval.Mem zero (χ (A.fallingEigenvalue J j)))
        (RatioInterval.Mem zero (χ (A.risingEigenvalue K k)))) :=
  (h.bisect i j k).zero_mem

/-- Every rational solution of `det (x 1 - A) = 0` lies in one of the three bisections.
Taking all levels zero gives the original intervals. The equation uses ratio equivalence. -/
theorem mem_of_det_shifted_eq_zero {A : RationalMat3} {I J K : RatioInterval}
    (h : A.Isolates I J K) {x : FiniteRatio} (root : Equivalent (A.shifted x).det zero)
    (i j k : Nat) :
    Or (RatioInterval.Mem x (A.risingEigenvalue I i))
      (Or (RatioInterval.Mem x (A.fallingEigenvalue J j))
        (RatioInterval.Mem x (A.risingEigenvalue K k))) :=
  (h.bisect i j k).mem_of_root (equivalent_trans (equivalent_symm (A.det_shifted x)) root)

/-- If the supplied intervals are at most `2^s` wide, the three bisections read from level `s` on
are ordered, nested and at most `2^-k` wide at level `k`. -/
theorem isDyadic_eigenvalues {A : RationalMat3} {I J K : RatioInterval} (h : A.Isolates I J K)
    {s : Nat} (hI : Le I.width (twoPow s)) (hJ : Le J.width (twoPow s))
    (hK : Le K.width (twoPow s)) :
    And (IsDyadic (sample (shift s) (A.risingEigenvalue I)))
      (And (IsDyadic (sample (shift s) (A.fallingEigenvalue J)))
        (IsDyadic (sample (shift s) (A.risingEigenvalue K)))) :=
  And.intro (RatioInterval.Sequence.isDyadic_bisect _ h.orderedFirst hI)
    (And.intro (RatioInterval.Sequence.isDyadic_bisect _ h.orderedSecond hJ)
      (RatioInterval.Sequence.isDyadic_bisect _ h.orderedThird hK))

/-! ### A worked matrix -/

private abbrev two : Nat := Nat.one.succ
private abbrev three : Nat := two.succ
private abbrev four : Nat := three.succ
private abbrev five : Nat := four.succ
private abbrev seven : Nat := five.succ.succ
private abbrev eight : Nat := seven.succ

/-- The symmetric matrix with rows `(2, 1, 0)`, `(1, 2, 1)` and `(0, 1, 2)`. -/
def path : RationalMat3 :=
  ⟨natDiv Nat.one.succ Nat.one, one, zero, one, natDiv Nat.one.succ Nat.one, one, zero, one,
    natDiv Nat.one.succ Nat.one⟩

private theorem negative {x : FiniteRatio} {m n : Nat} (h : Equivalent x (natDiv m n).neg) :
    Le x zero :=
  FiniteRatio.le_congr (equivalent_symm h) (equivalent_refl zero)
    (FiniteRatio.neg_nonpos (FiniteRatio.natDiv_nonneg m n))

private theorem nonnegative {x : FiniteRatio} {m n : Nat} (h : Equivalent x (natDiv m n)) :
    Le zero x :=
  FiniteRatio.le_congr (equivalent_refl zero) (equivalent_symm h) (FiniteRatio.natDiv_nonneg m n)

/-- The intervals `[0, 1]`, `[3/2, 5/2]` and `[3, 4]` isolate the three eigenvalues of the matrix
with rows `(2, 1, 0)`, `(1, 2, 1)` and `(0, 1, 2)`. -/
theorem path_isolates :
    let two : Nat := Nat.one.succ
    let three : Nat := two.succ
    path.Isolates ⟨zero, one⟩ ⟨natDiv three two, natDiv three.succ.succ two⟩
      ⟨natDiv three Nat.one, natDiv three.succ Nat.one⟩ :=
  have p1 : Nat.lt Nat.zero Nat.one := Nat.zero_lt_one
  have p2 : Nat.lt Nat.zero two := Nat.zero_lt_succ _
  Triple.mk FiniteRatio.zero_le_one
    ((FiniteRatio.natDiv_le_iff p2 p2).mpr (Nat.le.intro (k := four) rfl))
    ((FiniteRatio.natDiv_le_iff p1 p1).mpr (Nat.le.intro (k := Nat.one) rfl))
    ((FiniteRatio.natDiv_lt_iff (m := Nat.one) (n := Nat.one) (m' := three) p1 p2).mpr
      (Nat.le.intro (k := Nat.zero) rfl))
    ((FiniteRatio.natDiv_lt_iff p2 p1).mpr (Nat.le.intro (k := Nat.zero) rfl))
    (And.intro (negative (m := four) (n := Nat.one) rfl)
      (nonnegative (m := Nat.one) (n := Nat.one) rfl))
    (And.intro (negative (m := seven) (n := eight) rfl)
      (nonnegative (m := seven) (n := eight) rfl))
    (And.intro (negative (m := Nat.one) (n := Nat.one) rfl)
      (nonnegative (m := four) (n := Nat.one) rfl))

end RationalMat3

end Omega

/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial.Multiplicity
public import OmegaMath.Arithmetic.RootIsolation.RealRoots

/-!
Omega original.

Multiplicities of the real roots of a nonzero polynomial `p` with rational coefficients. A real
number `x` has the multiplicity `m` when the divided-power derivatives of `p` of all orders below
`m` vanish at `x` and the one of order `m` does not. The separable decomposition
`p = c q₁ q₂² ... qₙⁿ` splits the real roots by their multiplicity: the real roots of `qₘ` are those
of multiplicity `m`. For an interval of the list `realRoots p` the multiplicity of its root is
computed by looking for the first `qₘ` that changes sign between the two rational endpoints.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (Le Lt Equivalent zero)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)
open RatioInterval (AvoidsZero)
open RatioInterval.Sequence (IsDyadic Overlap)
open CoeffList (Same hasse)
open CommRingOps (Divides Comaximal)

/-! ### The decomposition over the ratios -/

/-- The separable decomposition `[q₁, q₂, ..., qₙ]` of `p`: the polynomial `p` is a constant times
`q₁ q₂² ... qₙⁿ`. -/
def separableParts (p : List FiniteRatio) : List (List FiniteRatio) :=
  FieldPolynomial.separableParts rationalField fieldTest p

/-- The factor of `p` whose roots have the multiplicity `i + 1`; it is one for all `i` beyond the
end of the list. -/
def separableFactor (p : List FiniteRatio) (i : Nat) : List FiniteRatio :=
  FieldPolynomial.entry rationalField (separableParts p) i

/-- The product `q₁ ^ n * q₂ ^ (n + 1) * ...` for a list `[q₁, q₂, ...]`. -/
def powerProduct (L : List (List FiniteRatio)) (n : Nat) : List FiniteRatio :=
  FieldPolynomial.powerProduct rationalField L n

/-- The list `separableParts p` is the separable decomposition of a nonzero polynomial `p`. -/
theorem isSeparableDecomposition {p : List FiniteRatio} (hp : Not (Same ratios p List.nil)) :
    FieldPolynomial.IsSeparableDecomposition rationalField fieldTest p (separableParts p) :=
  FieldPolynomial.isSeparableDecomposition_separableParts fieldTest rationalFieldLaws
    torsionFree hp

/-- A nonzero polynomial is its highest coefficient times `q₁ q₂² ... qₙⁿ`. -/
theorem eqv_powerProduct {p : List FiniteRatio} (hp : Not (Same ratios p List.nil)) :
    Same ratios p (polynomials.mul (CoeffList.C (lead p))
      (powerProduct (separableParts p) Nat.zero.succ)) :=
  (isSeparableDecomposition hp).eqv_powers

/-- Polynomials `u`, `v` with `u q + v q' = 1` for each factor `q` of the decomposition. -/
def separationFactor {p : List FiniteRatio} (hp : Not (Same ratios p List.nil)) (i : Nat) :
    Separation (separableFactor p i) :=
  separationOfGcd (separableFactor p i)
    ((FieldPolynomial.separable_iff_gcd fieldTest rationalFieldLaws).mp
      ((isSeparableDecomposition hp).separable_entry rationalFieldLaws i))

/-- The factors `left` and `right` of the extended Euclidean algorithm combine two different factors
of the decomposition to one. -/
theorem combination_separableFactor {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    {i j : Nat} (ij : Not (Eq i j)) :
    let s := extendedGcd (separableFactor p i) (separableFactor p j)
    Same ratios (polynomials.add (polynomials.mul s.left (separableFactor p i))
      (polynomials.mul s.right (separableFactor p j))) polynomials.one :=
  FieldPolynomial.combination_eqv_one fieldTest rationalFieldLaws
    ((FieldPolynomial.comaximal_iff fieldTest rationalFieldLaws).mp
      ((isSeparableDecomposition hp).comaximal rationalFieldLaws ij))

/-! ### Multiplicity -/

/-- The multiplicity of the real number `x` as a zero of `p` is `m`: the divided-power derivatives
of `p` of all orders below `m` vanish at `x`, and some interval value at `x` of the one of order `m`
avoids zero. The multiplicity zero means that `p` does not vanish at `x`. -/
structure HasMultiplicity (p : List FiniteRatio) (x : Nat → RatioInterval) (m : Nat) : Prop where
  isDyadic : IsDyadic x
  below : ∀ k, Nat.lt k m → IsRoot (hasse ratios k p) x
  exact : Exists (fun k => AvoidsZero (evaluate (hasse ratios m p) x k))

/-- A number has at most one multiplicity. -/
theorem HasMultiplicity.unique {p : List FiniteRatio} {x : Nat → RatioInterval} {m n : Nat}
    (h : HasMultiplicity p x m) (g : HasMultiplicity p x n) : Eq m n :=
  have half {m n : Nat} (h : HasMultiplicity p x m) (g : HasMultiplicity p x n) : Nat.le n m :=
    (Nat.lt_or_ge m n).elim (fun l => h.exact.elim (fun k a =>
      False.elim ((g.below m l).not_avoidsZero k a))) (fun l => l)
  Nat.le_antisymm (half g h) (half h g)

/-- A number is a real root exactly when its multiplicity is positive. -/
theorem HasMultiplicity.isRoot_iff {p : List FiniteRatio} {x : Nat → RatioInterval} {m : Nat}
    (h : HasMultiplicity p x m) : Iff (IsRoot p x) (Nat.lt Nat.zero m) :=
  have zeroth := CoeffList.hasse_zero ratiosLaws p
  Iff.intro
    (fun r => (Nat.lt_or_ge Nat.zero m).elim (fun l => l) (fun l => h.exact.elim (fun k a =>
      False.elim ((r.of_same (polynomialsLaws.symm zeroth)).not_avoidsZero k
        (Eq.subst (motive := fun m => AvoidsZero (evaluate (hasse ratios m p) x k))
          (Nat.le_antisymm l (Nat.zero_le m)) a)))))
    (fun l => (h.below Nat.zero l).of_same zeroth)

/-- The polynomial one has no real root. -/
theorem not_isRoot_one {x : Nat → RatioInterval} : Not (IsRoot polynomials.one x) := fun h =>
  h.not_of_comaximal (Comaximal.of_unit polynomialsLaws polynomials.one
    (Divides.refl polynomialsLaws polynomials.one)) h

/-- A real root of the factor with the index `i` is a real root of `p` of multiplicity `i + 1`. -/
theorem IsRoot.hasMultiplicity {p : List FiniteRatio} {x : Nat → RatioInterval} {i : Nat}
    (h : IsRoot (separableFactor p i) x) (hp : Not (Same ratios p List.nil)) :
    HasMultiplicity p x i.succ :=
  have d := (isSeparableDecomposition hp).derivatives rationalFieldLaws hp i
  HasMultiplicity.mk h.isDyadic (fun k l => h.of_divides (d.left k (Nat.le_of_succ_le_succ l)))
    ((avoidsZero_of_comaximal d.right h.isDyadic).elim (fun k a =>
      ⟨k, a.elim (fun a => False.elim (h.not_avoidsZero k a)) (fun a => a)⟩))

/-- Every real root of a nonzero polynomial is a real root of one of the factors. -/
theorem IsRoot.exists_separableFactor {p : List FiniteRatio} {x : Nat → RatioInterval}
    (h : IsRoot p x) (hp : Not (Same ratios p List.nil)) :
    Exists (fun i => And (Nat.lt i (separableParts p).length) (IsRoot (separableFactor p i) x)) :=
  have whole : IsRoot (FieldPolynomial.product rationalField (separableParts p)) x :=
    ((isRoot_separablePart_iff hp x).mpr h).of_same (polynomialsLaws.symm
      (FieldPolynomial.product_separableParts fieldTest rationalFieldLaws torsionFree hp))
  List.rec (motive := fun L => IsRoot (FieldPolynomial.product rationalField L) x →
      Exists (fun i => And (Nat.lt i L.length)
        (IsRoot (FieldPolynomial.entry rationalField L i) x)))
    (fun h => False.elim (not_isRoot_one h))
    (fun _ L ih h => (isRoot_mul_iff.mp h).elim
      (fun h => ⟨Nat.zero, And.intro (Nat.succ_le_succ (Nat.zero_le L.length)) h⟩)
      (fun h => (ih h).elim (fun i hi =>
        ⟨i.succ, And.intro (Nat.succ_le_succ hi.left) hi.right⟩))) (separableParts p) whole

/-- **Roots by multiplicity.** The real roots of the factor with the index `i` are exactly the real
numbers of multiplicity `i + 1`. -/
theorem isRoot_separableFactor_iff {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    (x : Nat → RatioInterval) (i : Nat) :
    Iff (IsRoot (separableFactor p i) x) (HasMultiplicity p x i.succ) :=
  Iff.intro (fun h => h.hasMultiplicity hp)
    (fun h => ((h.isRoot_iff.mpr (Nat.succ_le_succ (Nat.zero_le i))).exists_separableFactor
      hp).elim (fun _ hj => Eq.subst (motive := fun i => IsRoot (separableFactor p i) x)
        (Nat.succ.inj ((hj.right.hasMultiplicity hp).unique h)) hj.right))

/-- Every real root of a nonzero polynomial has a multiplicity, which is positive and at most the
length of the decomposition. -/
theorem IsRoot.exists_multiplicity {p : List FiniteRatio} {x : Nat → RatioInterval}
    (h : IsRoot p x) (hp : Not (Same ratios p List.nil)) :
    Exists (fun m => And (HasMultiplicity p x m)
      (And (Nat.lt Nat.zero m) (Nat.le m (separableParts p).length))) :=
  (h.exists_separableFactor hp).elim (fun i hi => ⟨i.succ, And.intro (hi.right.hasMultiplicity hp)
    (And.intro (Nat.succ_le_succ (Nat.zero_le i)) hi.left)⟩)

/-- Equal real roots have the same multiplicity. -/
theorem HasMultiplicity.congr {p : List FiniteRatio} {x y : Nat → RatioInterval} {m : Nat}
    (h : HasMultiplicity p x m) (hx : IsRoot p x) (hp : Not (Same ratios p List.nil))
    (hy : IsDyadic y) (o : Overlap x y) : HasMultiplicity p y m :=
  (hx.exists_separableFactor hp).elim (fun _ hi =>
    Eq.subst (motive := HasMultiplicity p y) ((hi.right.hasMultiplicity hp).unique h)
      ((hi.right.congr hy o).hasMultiplicity hp))

/-! ### The multiplicity of a computed interval -/

/-- The first `n + i` such that the entry at the index `i` of the list has values of strictly
opposite signs at the two endpoints, and zero if there is none. -/
def firstChange (L : List (List FiniteRatio)) (I : RatioInterval) (n : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.zero)
    (fun q _ rest n => ifPos ((value q I.lower).mul (value q I.upper)).neg n (rest n.succ)) L n

/-- The multiplicity of the real root of `p` in an interval of the list `realRoots p`. -/
def multiplicity (p : List FiniteRatio) (I : RatioInterval) : Nat :=
  firstChange (separableParts p) I Nat.zero.succ

/-- The endpoint values have a negative product exactly when the sign changes strictly. -/
theorem strictSignChange_iff {f : FiniteRatio → FiniteRatio} {I : RatioInterval} :
    Iff (Lt zero ((f I.lower).mul (f I.upper)).neg) (StrictSignChange f I) :=
  have R := rationalRingLaws
  have lift : ∀ {a b : FiniteRatio}, Lt a zero → Lt zero b → Lt zero (a.mul b).neg :=
    fun {a b} ha hb => FiniteRatio.lt_congr (equivalent_refl _) (R.neg_mul a b)
      (FiniteRatio.mul_pos (FiniteRatio.neg_pos_of_neg ha) hb)
  Iff.intro
    (fun h =>
      have ne : Not (Equivalent ((f I.lower).mul (f I.upper)) zero) := fun z =>
        FiniteRatio.ne_zero_of_pos h
          (equivalent_trans (FiniteRatio.neg_congr z) FiniteRatio.neg_zero)
      have cases : ∀ {u : FiniteRatio}, Not (Equivalent u zero) → Or (Lt zero u) (Lt u zero) :=
        fun {u} n => (FiniteRatio.lt_or_le zero u).elim Or.inl (fun l =>
          (FiniteRatio.equivalent_or_lt_of_le l).elim (fun e => False.elim (n e)) Or.inr)
      have clash : Lt zero ((f I.lower).mul (f I.upper)) → False := fun g =>
        lt_iff_not_le.mp h (FiniteRatio.neg_nonpos g.left)
      have neg_mul_neg : Equivalent ((f I.lower).neg.mul (f I.upper).neg)
          ((f I.lower).mul (f I.upper)) :=
        equivalent_trans (R.neg_mul _ _) (equivalent_trans
          (FiniteRatio.neg_congr (R.mul_neg _ _)) (R.neg_neg _))
      (cases (fun z => ne (ratiosLaws.mul_of_left_zero z _))).elim
        (fun a => (cases (fun z => ne (ratiosLaws.mul_of_right_zero _ z))).elim
          (fun b => False.elim (clash (FiniteRatio.mul_pos a b)))
          (fun b => Or.inr (And.intro a b)))
        (fun a => (cases (fun z => ne (ratiosLaws.mul_of_right_zero _ z))).elim
          (fun b => Or.inl (And.intro a b))
          (fun b => False.elim (clash (FiniteRatio.lt_congr (equivalent_refl _) neg_mul_neg
            (FiniteRatio.mul_pos (FiniteRatio.neg_pos_of_neg a)
              (FiniteRatio.neg_pos_of_neg b)))))))
    (fun h => h.elim (fun h => lift h.left h.right)
      (fun h => FiniteRatio.lt_congr (equivalent_refl _) (FiniteRatio.neg_congr (R.mul_comm _ _))
        (lift h.right h.left)))

private theorem firstChange_spec (I : RatioInterval) (L : List (List FiniteRatio)) :
    ∀ n i : Nat, StrictSignChange (value (FieldPolynomial.entry rationalField L i)) I →
      Nat.lt i L.length → Exists (fun j => And (Eq (firstChange L I n) (n.add j))
        (StrictSignChange (value (FieldPolynomial.entry rationalField L j)) I)) :=
  List.rec (motive := fun L => ∀ n i : Nat,
      StrictSignChange (value (FieldPolynomial.entry rationalField L i)) I →
      Nat.lt i L.length → Exists (fun j => And (Eq (firstChange L I n) (n.add j))
        (StrictSignChange (value (FieldPolynomial.entry rationalField L j)) I)))
    (fun _ i _ l => False.elim (Nat.not_succ_le_zero i l))
    (fun q L ih n i h l => ifPos_elim ((value q I.lower).mul (value q I.upper)).neg
      (fun t => Exists (fun j => And (Eq t (n.add j)) (StrictSignChange (value
        (FieldPolynomial.entry rationalField (List.cons q L) j)) I)))
      (fun pos => ⟨Nat.zero, And.intro rfl (strictSignChange_iff.mp pos)⟩)
      (fun few => Nat.rec (motive := fun i => StrictSignChange (value
          (FieldPolynomial.entry rationalField (List.cons q L) i)) I →
            Nat.lt i (List.cons q L).length → Exists (fun j =>
              And (Eq (firstChange L I n.succ) (n.add j)) (StrictSignChange (value
                (FieldPolynomial.entry rationalField (List.cons q L) j)) I)))
        (fun h _ => False.elim (lt_iff_not_le.mp (strictSignChange_iff.mpr h) few))
        (fun i _ h l => (ih n.succ i h (Nat.le_of_succ_le_succ l)).elim (fun j hj =>
          ⟨j.succ, And.intro (hj.left.trans (Nat.succ_add n j)) hj.right⟩)) i h l)) L

/-- **Computed multiplicities.** For every interval `I` of the list `realRoots p`, the computed
number `multiplicity p I` is the multiplicity of the real root of `p` in `I`. -/
theorem hasMultiplicity_realRoot {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    {I : RatioInterval} (m : List.Mem I (realRoots p hp)) :
    HasMultiplicity p (realRoot p I) (multiplicity p I) :=
  have l := polynomialsLaws
  have part (i : Nat) : polynomials.Divides (separableFactor p i) (separablePart p) :=
    Divides.congr l (l.refl _)
      (FieldPolynomial.product_separableParts fieldTest rationalFieldLaws torsionFree hp)
      (FieldPolynomial.entry_divides_product rationalFieldLaws (separableParts p) i)
  have decide (i : Nat) := isRoot_rootIn_iff_of_divides (separation p hp) (part i) m
  ((realRoots_root_unique hp m).left.left.exists_separableFactor hp).elim (fun i hi =>
    (firstChange_spec I (separableParts p) Nat.zero.succ i ((decide i).mp hi.right)
      hi.left).elim (fun j hj => Eq.subst (motive := HasMultiplicity p (realRoot p I))
        (hj.left.trans ((Nat.succ_add Nat.zero j).trans (congrArg Nat.succ (Nat.zero_add j)))).symm
        (((decide j).mpr hj.right).hasMultiplicity hp)))

end Omega.RatioPolynomial

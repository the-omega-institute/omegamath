/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.SmallEigenvalues
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Eigenvalues
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.RepeatedRoots
public import OmegaMath.Matrix.RationalMat2.Eigenvalues

/-!
Omega original.

Rational matrices of size two. The list of the real eigenvalues has two members exactly when the
discriminant of the characteristic polynomial is not negative, and it has none otherwise. For a
symmetric matrix the first member equals the bisection `lowerEigenvalue` and the second one the
bisection `upperEigenvalue`, which are defined from the entries. The rotation by a right angle has
no real eigenvalue, so symmetry cannot be dropped for matrices with real eigenvalues only.
-/

noncomputable section

@[expose] public section

namespace Omega

open CoeffList (Same coeff memberSum rootProduct)
open FiniteRatio (Le Lt Equivalent zero one dyadic twoPow equivalent_refl equivalent_symm
  equivalent_trans)
open Polynomial (Variables prove e0 e1 e2)
open RatioInterval.Sequence (RealNumber IsDyadic Precedes Overlap sample shift overlap_symm)
open RatioInterval.Sequence.RealNumber (ofRatio ring ringLaws ofRatio_isHom Equal)
open RatioInterval.Quadratic (Pair)
open RatioPolynomial (ratios value IsRoot toReal realValue realPolynomials realPolynomialsLaws)
open RationalMatrix (eigenvalueList IsEigenvalue)
open Determinant (charpoly rationalMat2Entries charpoly_rationalMat2)
open RangeMatrix (IsSymmetric)

namespace CoeffList

/-- The product of two linear factors. -/
theorem rootProduct_pair {B : Type} {relation : B → B → Prop} {r : CommRingOps B relation}
    (law : r.Laws) (a b : B) : Same r.toCommSemiringOps
      (rootProduct r (.cons a (.cons b .nil)))
      (.cons (r.mul a b) (.cons (r.neg (r.add a b)) (.cons r.one .nil))) := fun k =>
  let L := List.cons a (.cons b .nil)
  let E := rootProduct Polynomial.exprRing (.cons e0 (.cons e1 .nil))
  let vars : Variables B := .cons a (.cons b (.nil r))
  have monic := isMonic_rootProduct law L
  Nat.casesOn (motive := fun k => r.eqv (coeff r.toCommSemiringOps (rootProduct r L) k)
      (coeff r.toCommSemiringOps
        (.cons (r.mul a b) (.cons (r.neg (r.add a b)) (.cons r.one .nil))) k)) k
    (prove r law vars (coeff Polynomial.exprRing.toCommSemiringOps E Nat.zero) (e0.mul e1) rfl)
    (fun k => Nat.casesOn (motive := fun k => r.eqv
        (coeff r.toCommSemiringOps (rootProduct r L) k.succ) (coeff r.toCommSemiringOps
          (.cons (r.mul a b) (.cons (r.neg (r.add a b)) (.cons r.one .nil))) k.succ)) k
      (prove r law vars (coeff Polynomial.exprRing.toCommSemiringOps E Nat.zero.succ)
        (e0.add e1).neg rfl)
      (fun k => Nat.casesOn (motive := fun k => r.eqv
          (coeff r.toCommSemiringOps (rootProduct r L) k.succ.succ) (coeff r.toCommSemiringOps
            (.cons (r.mul a b) (.cons (r.neg (r.add a b)) (.cons r.one .nil))) k.succ.succ)) k
        monic.top
        (fun k => monic.above k.succ.succ.succ (Nat.succ_le_succ (Nat.succ_le_succ
          (Nat.succ_le_succ (Nat.zero_le k)))))))

end CoeffList

namespace RationalMat2

/-! ### The discriminant -/

/-- A rational matrix of size two with a negative discriminant has no real eigenvalue. -/
theorem not_isEigenvalue_of_disc_neg {A : RationalMat2} (h : Lt A.disc zero)
    {x : Nat → RatioInterval} : Not (IsEigenvalue 2 (rationalMat2Entries A) x) := fun hx =>
  let c := A.disc.neg.half.half
  have gap : Lt zero A.disc.neg := FiniteRatio.neg_pos_of_neg h
  have four : Equivalent ((c.add c).add (c.add c)) A.disc.neg :=
    equivalent_trans (FiniteRatio.add_congr (FiniteRatio.half_add_half _)
      (FiniteRatio.half_add_half _)) (FiniteRatio.half_add_half _)
  RatioPolynomial.BoundedBelow.not_isRoot (f := A.characteristic)
    (Exists.intro c (And.intro (FiniteRatio.half_pos (FiniteRatio.half_pos gap)) (fun q =>
      let v := value A.characteristic q
      let y := (q.add q).sub A.trace
      have square : Le zero (y.mul y) := (FiniteRatio.le_total zero y).elim
        (fun g => FiniteRatio.mul_nonneg g g)
        (fun g => FiniteRatio.le_congr (equivalent_refl zero)
          (prove rationalRing rationalRingLaws (.cons y (.nil rationalRing))
            (e0.neg.mul e0.neg) (e0.mul e0) rfl)
          (FiniteRatio.mul_nonneg (FiniteRatio.neg_nonneg g) (FiniteRatio.neg_nonneg g)))
      have bound : Le ((c.add c).add (c.add c)) ((v.add v).add (v.add v)) :=
        FiniteRatio.le_congr (equivalent_trans (rationalRingLaws.zero_add _)
            (equivalent_symm four))
          (equivalent_symm (RatioInterval.Quadratic.four_value A.trace A.det q))
          (FiniteRatio.add_le_add_right square A.disc.neg)
      (FiniteRatio.lt_or_le v c).elim
        (fun l =>
          have two := FiniteRatio.add_lt_add_of_lt_of_le l l.left
          False.elim (FiniteRatio.lt_iff_not_le.mp
            (FiniteRatio.add_lt_add_of_lt_of_le two two.left) bound))
        (fun l => l)))) x
    ((A.isRoot_characteristic_iff x).mpr hx)

/-- The two enclosures of a pair are roots of the characteristic polynomial. -/
theorem isRoot_of_pair {A : RationalMat2} {S U : Nat → RatioInterval} (hS : IsDyadic S)
    (hU : IsDyadic U) (pair : ∀ k, Pair A.trace A.det (S k) (U k)) :
    And (IsRoot A.characteristic S) (IsRoot A.characteristic U) :=
  have order := fun I => RatioPolynomial.ordered_horner A.characteristic I
  ⟨⟨hS, fun k => (RatioInterval.mem_iff_of_ordered (order (S k))).mp
      (pair k).zero_mem.left⟩,
    ⟨hU, fun k => (RatioInterval.mem_iff_of_ordered (order (U k))).mp
      (pair k).zero_mem.right⟩⟩

private theorem sum_of_pair {A : RationalMat2} {s u : RealNumber}
    (pair : ∀ k, Pair A.trace A.det (s.val k) (u.val k)) :
    Equal (ring.add s u) (ofRatio A.trace) := fun k => (pair k.succ).overlap_add

private theorem product_of_pair {A : RationalMat2} {s u : RealNumber}
    (pair : ∀ k m, Pair A.trace A.det (s.val k) (u.val m)) :
    Equal (ring.mul s u) (ofRatio A.det) := fun _ => (pair _ _).overlap_mul

private theorem not_reversed {A : RationalMat2} {S U : Nat → RatioInterval}
    (pair : ∀ k, Pair A.trace A.det (S k) (U k)) : Not (Precedes U S) := fun h =>
  h.elim (fun k l =>
    have p := pair k
    have lower := FiniteRatio.lt_of_lt_of_le l p.orderedLower
    have high := FiniteRatio.lt_of_le_of_lt p.orderedUpper lower
    FiniteRatio.lt_iff_not_le.mp (FiniteRatio.add_lt_add_of_lt_of_le high high.left)
      (FiniteRatio.le_trans p.below p.above))

/-- If a pair of sequences encloses the two zeros of the characteristic polynomial, then the matrix
has two real eigenvalues, counted with multiplicity. -/
theorem length_eigenvalueList_of_pair {A : RationalMat2} {S U : Nat → RatioInterval}
    (hS : IsDyadic S) (hU : IsDyadic U) (pair : ∀ k m, Pair A.trace A.det (S k) (U m)) :
    Eq (eigenvalueList 2 (rationalMat2Entries A)).length 2 :=
  let m := rationalMat2Entries A
  let χ := charpoly rationalRing 2 m
  let s : RealNumber := ⟨S, hS⟩
  let u : RealNumber := ⟨U, hU⟩
  let P := realPolynomialsLaws
  have sum : Equal (ring.add s u) (ofRatio A.trace) := sum_of_pair (fun k => pair k k)
  have product : Equal (ring.mul s u) (ofRatio A.det) := product_of_pair pair
  have image : realPolynomials.eqv (toReal χ) (toReal A.characteristic) :=
    (RangeMatrix.map_isRingHom rationalRingLaws ringLaws ofRatio_isHom).congr
      (charpoly_rationalMat2 A)
  have same : realPolynomials.eqv (toReal A.characteristic)
      (.cons (ring.mul s u) (.cons (ring.neg (ring.add s u)) (.cons ring.one .nil))) := fun k =>
    Nat.casesOn (motive := fun k => Equal (coeff ring.toCommSemiringOps (toReal A.characteristic) k)
        (coeff ring.toCommSemiringOps (.cons (ring.mul s u)
          (.cons (ring.neg (ring.add s u)) (.cons ring.one .nil))) k)) k (ringLaws.symm product)
      (fun k => Nat.casesOn (motive := fun k => Equal
          (coeff ring.toCommSemiringOps (toReal A.characteristic) k.succ)
          (coeff ring.toCommSemiringOps (.cons (ring.mul s u)
            (.cons (ring.neg (ring.add s u)) (.cons ring.one .nil))) k.succ)) k
        (ringLaws.trans (ofRatio_isHom.map_neg rationalRingLaws ringLaws A.trace)
          (ringLaws.neg_congr (ringLaws.symm sum))) (fun _ => ringLaws.refl _))
  have split : realPolynomials.eqv (toReal χ) (realPolynomials.mul (CoeffList.C ring.one)
      (rootProduct ring (.cons s (.cons u .nil)))) :=
    P.trans image (P.trans same (P.trans (P.symm (CoeffList.rootProduct_pair ringLaws s u))
      (P.symm (P.one_mul _))))
  (RationalMatrix.length_eigenvalueList_eq_total 2 m).trans
    ((RatioPolynomial.total_multiplicity_eq_degree_of_split (RationalMatrix.charpoly_ne_zero 2 m)
      split).trans (RationalMatrix.degree_charpoly 2 m))

/-- **The two eigenvalues in order.** If a pair of sequences encloses the two zeros of the
characteristic polynomial, then the list of the real eigenvalues has two members. The first one
equals the lower enclosure and the second one the upper enclosure. -/
theorem eigenvalueList_of_pair {A : RationalMat2} {S U : Nat → RatioInterval}
    (hS : IsDyadic S) (hU : IsDyadic U) (pair : ∀ k m, Pair A.trace A.det (S k) (U m)) :
    Exists fun x : RealNumber => Exists fun y : RealNumber =>
      And (Eq (eigenvalueList 2 (rationalMat2Entries A)) (.cons x (.cons y .nil)))
        (And (Overlap x.val S) (Overlap y.val U)) :=
  let m := rationalMat2Entries A
  let hp := RationalMatrix.charpoly_ne_zero 2 m
  let L := eigenvalueList 2 m
  let s : RealNumber := ⟨S, hS⟩
  let u : RealNumber := ⟨U, hU⟩
  have len : Eq L.length 2 := length_eigenvalueList_of_pair hS hU pair
  have root : IsRoot (charpoly rationalRing 2 m) S :=
    (A.isRoot_characteristic_iff S).mp (isRoot_of_pair hS hU (fun k => pair k k)).left
  have total : Equal (memberSum ring L) (ring.add s u) :=
    ringLaws.trans (RationalMatrix.memberSum_eigenvalueList len)
      (ringLaws.trans (ofRatio_isHom.congr (rationalRingLaws.add_congr
          (rationalRingLaws.zero_add A.a) (equivalent_refl A.d)))
        (ringLaws.symm (sum_of_pair (fun k => pair k k))))
  have member := RatioPolynomial.exists_mem_repeatedRoots hp root
  have order := RatioPolynomial.pairwise_repeatedRoots hp
  have other : ∀ a b c d : RealNumber, Equal a c → Equal (ring.add a b) (ring.add c d) →
      Equal b d := fun a b c d h e => ringLaws.trans
    (prove ring ringLaws (.cons a (.cons b (.nil ring))) e1 ((e0.add e1).sub e0) rfl)
    (ringLaws.trans (ringLaws.sub_congr e h)
      (prove ring ringLaws (.cons c (.cons d (.nil ring))) ((e0.add e1).sub e0) e1 rfl))
  have main : ∀ x y : RealNumber, Equal (ring.add x (ring.add y ring.zero)) (ring.add s u) →
      Or (Eq x y) (Precedes x.val y.val) →
      (Exists fun z : RealNumber => And (List.Mem z (.cons x (.cons y .nil))) (Overlap S z.val)) →
        And (Overlap x.val S) (Overlap y.val U) := fun x y e order member =>
    have e' : Equal (ring.add x y) (ring.add s u) := ringLaws.trans
      (ringLaws.add_congr (ringLaws.refl x) (ringLaws.symm (ringLaws.add_zero y))) e
    member.elim (fun _ hz => (List.mem_cons.mp hz.left).elim
      (fun h =>
        have first : Equal x s := Eq.subst (motive := fun z => Equal z s) h (overlap_symm hz.right)
        ⟨first, other x y s u first e'⟩)
      (fun h => (List.mem_cons.mp h).elim
        (fun h =>
          have second : Equal y s := Eq.subst (motive := fun z => Equal z s) h
            (overlap_symm hz.right)
          have first : Equal x u := other y x s u second (ringLaws.trans (ringLaws.add_comm y x) e')
          order.elim
            (fun same => ⟨Eq.subst (motive := fun z => Equal z s) same.symm second,
              Eq.subst (motive := fun z => Equal z u) same first⟩)
            (fun before => False.elim (not_reversed (fun k => pair k k)
              (before.congr x.property.nested hU y.property.nested hS first second))))
        (fun h => False.elim (List.not_mem_nil h))))
  List.casesOn (motive := fun L => Eq L.length 2 → Equal (memberSum ring L) (ring.add s u) →
      List.Pairwise (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val)) L →
      (Exists fun z : RealNumber => And (List.Mem z L) (Overlap S z.val)) →
      Exists fun x : RealNumber => Exists fun y : RealNumber =>
        And (Eq L (.cons x (.cons y .nil))) (And (Overlap x.val S) (Overlap y.val U))) L
    (fun e => False.elim (Nat.succ_ne_zero _ e.symm))
    (fun x L => List.casesOn (motive := fun L => Eq (List.cons x L).length 2 →
        Equal (memberSum ring (.cons x L)) (ring.add s u) →
        List.Pairwise (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val)) (.cons x L) →
        (Exists fun z : RealNumber => And (List.Mem z (.cons x L)) (Overlap S z.val)) →
        Exists fun x' : RealNumber => Exists fun y : RealNumber =>
          And (Eq (List.cons x L) (.cons x' (.cons y .nil)))
            (And (Overlap x'.val S) (Overlap y.val U))) L
      (fun e => False.elim (Nat.succ_ne_zero _ (Nat.succ.inj e).symm))
      (fun y L => List.casesOn (motive := fun L => Eq (List.cons x (.cons y L)).length 2 →
          Equal (memberSum ring (.cons x (.cons y L))) (ring.add s u) →
          List.Pairwise (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val))
            (.cons x (.cons y L)) →
          (Exists fun z : RealNumber => And (List.Mem z (.cons x (.cons y L)))
            (Overlap S z.val)) →
          Exists fun x' : RealNumber => Exists fun y' : RealNumber =>
            And (Eq (List.cons x (.cons y L)) (.cons x' (.cons y' .nil)))
              (And (Overlap x'.val S) (Overlap y'.val U))) L
        (fun _ total order member => ⟨x, y, rfl, main x y total
          ((List.pairwise_cons.mp order).left y (List.Mem.head _)) member⟩)
        (fun _ _ e => False.elim (Nat.succ_ne_zero _ (Nat.succ.inj (Nat.succ.inj e))))))
    len total order member

/-- **Real eigenvalues and the discriminant.** A rational matrix of size two has two real
eigenvalues, counted with multiplicity, exactly when the discriminant of its characteristic
polynomial is not negative. -/
theorem length_eigenvalueList_iff (A : RationalMat2) :
    Iff (Eq (eigenvalueList 2 (rationalMat2Entries A)).length 2) (Le zero A.disc) :=
  let m := rationalMat2Entries A
  ⟨fun e => (FiniteRatio.lt_or_le A.disc zero).elim
      (fun l => List.casesOn (motive := fun L => Eq L.length 2 →
          (∀ x, List.Mem x L → IsEigenvalue 2 m x.val) → Le zero A.disc) (eigenvalueList 2 m)
        (fun e _ => False.elim (Nat.succ_ne_zero _ e.symm))
        (fun _ _ _ root => False.elim (not_isEigenvalue_of_disc_neg l (root _ (List.Mem.head _))))
        e (fun _ => RatioPolynomial.isRoot_of_mem_repeatedRoots
          (RationalMatrix.charpoly_ne_zero 2 m))) (fun l => l),
    fun h =>
      have start := RatioInterval.Quadratic.pair_start h
      length_eigenvalueList_of_pair
        (RatioInterval.Sequence.isDyadic_bisect _ start.orderedLower
          (FiniteRatio.le_twoPow_leastExponent _))
        (RatioInterval.Sequence.isDyadic_bisect _ start.orderedUpper
          (FiniteRatio.le_twoPow_leastExponent _))
        (fun _ _ => RatioInterval.Quadratic.pair_roots h _ _)⟩

/-- A rational matrix of size two with a negative discriminant has an empty list of real
eigenvalues. -/
theorem eigenvalueList_of_disc_neg {A : RationalMat2} (h : Lt A.disc zero) :
    Eq (eigenvalueList 2 (rationalMat2Entries A)) List.nil :=
  let m := rationalMat2Entries A
  List.casesOn (motive := fun L => (∀ x, List.Mem x L → IsEigenvalue 2 m x.val) → Eq L List.nil)
    (eigenvalueList 2 m) (fun _ => rfl)
    (fun _ _ root => False.elim (not_isEigenvalue_of_disc_neg h (root _ (List.Mem.head _))))
    (fun _ => RatioPolynomial.isRoot_of_mem_repeatedRoots (RationalMatrix.charpoly_ne_zero 2 m))

/-! ### Symmetric matrices -/

/-- The entries of a symmetric matrix of size two form a symmetric matrix in the general sense. -/
theorem Symmetric.isSymmetric {A : RationalMat2} (h : A.Symmetric) :
    IsSymmetric rationalRing 2 (rationalMat2Entries A) := fun i j hi hj =>
  have none : ∀ k : Nat, Nat.lt k.succ.succ 2 → False := fun _ l =>
    Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ l))
  let Goal := fun i j =>
    Equivalent (rationalMat2Entries A i j) (rationalMat2Entries A j i)
  Nat.casesOn (motive := fun i => Nat.lt i 2 → Goal i j) i
    (fun _ => Nat.casesOn (motive := fun j => Nat.lt j 2 → Goal Nat.zero j) j
      (fun _ => equivalent_refl _)
      (fun j => Nat.casesOn (motive := fun j => Nat.lt j.succ 2 → Goal Nat.zero j.succ) j
        (fun _ => h) (fun k l => False.elim (none k l))) hj)
    (fun i => Nat.casesOn (motive := fun i => Nat.lt i.succ 2 → Goal i.succ j) i
      (fun _ => Nat.casesOn (motive := fun j => Nat.lt j 2 → Goal Nat.zero.succ j) j
        (fun _ => equivalent_symm h)
        (fun j => Nat.casesOn (motive := fun j => Nat.lt j.succ 2 → Goal Nat.zero.succ j.succ) j
          (fun _ => equivalent_refl _) (fun k l => False.elim (none k l))) hj)
      (fun k l => False.elim (none k l))) hi

/-- **Agreement in size two.** For a symmetric rational matrix of size two the list of the real
eigenvalues has two members. The first one equals the bisection `lowerEigenvalue` and the second one
the bisection `upperEigenvalue`, both read from a level on at which their width is at most one. -/
theorem eigenvalueList_symmetric {A : RationalMat2} (h : A.Symmetric) {s : Nat}
    (hs : Le A.b.abs (twoPow s)) :
    Exists fun x : RealNumber => Exists fun y : RealNumber =>
      And (Eq (eigenvalueList 2 (rationalMat2Entries A)) (.cons x (.cons y .nil)))
        (And (Overlap x.val (sample (shift s) A.lowerEigenvalue))
          (Overlap y.val (sample (shift s) A.upperEigenvalue))) :=
  have rate := A.isDyadic_eigenvalues h hs
  eigenvalueList_of_pair rate.left rate.right (fun _ _ => (A.symmetric_trace_det h _ _).left)

/-! ### Examples without symmetry -/

/-- The rotation of the plane by a right angle. -/
def quarterTurn : RationalMat2 := ⟨zero, one.neg, one, zero⟩

/-- **Symmetry cannot be dropped.** The rotation by a right angle has no real eigenvalue. -/
theorem eigenvalueList_quarterTurn :
    Eq (eigenvalueList 2 (rationalMat2Entries quarterTurn)) List.nil :=
  have two : Lt zero (one.add one) := FiniteRatio.lt_congr (rationalRingLaws.add_zero zero)
    (equivalent_refl _) (FiniteRatio.add_lt_add_of_lt_of_le FiniteRatio.zero_lt_one
      FiniteRatio.zero_le_one)
  have four : Lt zero ((one.add one).add (one.add one)) :=
    FiniteRatio.lt_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
      (FiniteRatio.add_lt_add_of_lt_of_le two two.left)
  let d := (Polynomial.Expr.zero.mul .zero).sub (Polynomial.Expr.one.neg.mul .one)
  let t := Polynomial.Expr.zero.add .zero
  have value : Equivalent ((one.add one).add (one.add one)).neg quarterTurn.disc :=
    prove rationalRing rationalRingLaws (.nil rationalRing)
      ((Polynomial.Expr.one.add .one).add (Polynomial.Expr.one.add .one)).neg
      ((t.mul t).sub ((d.add d).add (d.add d))) rfl
  eigenvalueList_of_disc_neg (FiniteRatio.lt_congr value FiniteRatio.neg_zero
    (FiniteRatio.neg_lt_neg four))

/-- The multiplicities of the real eigenvalues of the rotation by a right angle do not add up to the
size. -/
theorem total_multiplicity_quarterTurn :
    Eq (RatioPolynomial.total
      (RatioPolynomial.multiplicity (charpoly rationalRing 2 (rationalMat2Entries quarterTurn)))
      (RationalMatrix.eigenvalueIntervals 2 (rationalMat2Entries quarterTurn))) Nat.zero :=
  (RationalMatrix.length_eigenvalueList_eq_total 2 _).symm.trans
    (congrArg List.length eigenvalueList_quarterTurn)

/-- The weights one and minus one. -/
def signWeights (i : Nat) : FiniteRatio :=
  Nat.casesOn (motive := fun _ => FiniteRatio) i one (fun _ => one.neg)

/-- **Positive weights are needed.** The rotation by a right angle becomes symmetric when the second
row is multiplied by minus one. So weights that are only different from zero do not force real
eigenvalues. -/
theorem quarterTurn_symmetricFor : And (∀ i, Not (Equivalent (signWeights i) zero))
    (RangeMatrix.SymmetricFor rationalRing 2 signWeights (rationalMat2Entries quarterTurn)) :=
  let M := rationalMat2Entries quarterTurn
  have none : ∀ k : Nat, Nat.lt k.succ.succ 2 → False := fun _ l =>
    Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ l))
  let Goal := fun i j => Equivalent ((signWeights i).mul (M i j)) ((signWeights j).mul (M j i))
  ⟨fun i => Nat.casesOn (motive := fun i => Not (Equivalent (signWeights i) zero)) i
      rationalFieldLaws.one_ne_zero (fun _ h => rationalFieldLaws.one_ne_zero
        (equivalent_trans (equivalent_symm (FiniteRatio.neg_neg one))
          (equivalent_trans (FiniteRatio.neg_congr h) FiniteRatio.neg_zero))),
    fun i j hi hj => Nat.casesOn (motive := fun i => Nat.lt i 2 → Goal i j) i
      (fun _ => Nat.casesOn (motive := fun j => Nat.lt j 2 → Goal Nat.zero j) j (fun _ => rfl)
        (fun j => Nat.casesOn (motive := fun j => Nat.lt j.succ 2 → Goal Nat.zero j.succ) j
          (fun _ => rfl) (fun k l => False.elim (none k l))) hj)
      (fun i => Nat.casesOn (motive := fun i => Nat.lt i.succ 2 → Goal i.succ j) i
        (fun _ => Nat.casesOn (motive := fun j => Nat.lt j 2 → Goal Nat.zero.succ j) j
          (fun _ => rfl)
          (fun j => Nat.casesOn (motive := fun j => Nat.lt j.succ 2 → Goal Nat.zero.succ j.succ) j
            (fun _ => rfl) (fun k l => False.elim (none k l))) hj)
        (fun k l => False.elim (none k l))) hi⟩

/-- The matrix that maps the second unit vector to the first one and the first one to zero. -/
def shiftMatrix : RationalMat2 := ⟨zero, one, zero, zero⟩

/-- Without symmetry a power of a matrix can be zero although the matrix is not zero: the square of
`shiftMatrix` is zero. -/
theorem shiftMatrix_square :
    And (Not (Equivalent (rationalMat2Entries shiftMatrix 0 1) zero))
      (∀ i j, Nat.lt i 2 → Nat.lt j 2 → Equivalent
        (RangeMatrix.product rationalRing 2 (rationalMat2Entries shiftMatrix)
          (rationalMat2Entries shiftMatrix) i j) zero) :=
  let M := rationalMat2Entries shiftMatrix
  have none : ∀ k : Nat, Nat.lt k.succ.succ 2 → False := fun _ l =>
    Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ l))
  let Goal := fun i j => Equivalent (RangeMatrix.product rationalRing 2 M M i j) zero
  ⟨rationalFieldLaws.one_ne_zero, fun i j hi hj =>
    Nat.casesOn (motive := fun i => Nat.lt i 2 → Goal i j) i
      (fun _ => Nat.casesOn (motive := fun j => Nat.lt j 2 → Goal Nat.zero j) j (fun _ => rfl)
        (fun j => Nat.casesOn (motive := fun j => Nat.lt j.succ 2 → Goal Nat.zero j.succ) j
          (fun _ => rfl) (fun k l => False.elim (none k l))) hj)
      (fun i => Nat.casesOn (motive := fun i => Nat.lt i.succ 2 → Goal i.succ j) i
        (fun _ => Nat.casesOn (motive := fun j => Nat.lt j 2 → Goal Nat.zero.succ j) j
          (fun _ => rfl)
          (fun j => Nat.casesOn (motive := fun j => Nat.lt j.succ 2 → Goal Nat.zero.succ j.succ) j
            (fun _ => rfl) (fun k l => False.elim (none k l))) hj)
        (fun k l => False.elim (none k l))) hi⟩

end RationalMat2

end Omega

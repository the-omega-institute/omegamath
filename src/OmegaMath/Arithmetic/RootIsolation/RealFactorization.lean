/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.RealValue
public import OmegaMath.Arithmetic.RootIsolation.TotalMultiplicity

/-!
Omega original.

Polynomials with only real roots. The computed real roots of a nonzero polynomial `p` with rational
coefficients, each repeated by its computed multiplicity, form a list of real numbers whose length
is at most the degree of `p`. Equality holds exactly when `p` is a constant times a product of
linear factors over the real numbers. Then `p` is its highest coefficient times the product of the
factors `X - x` for the members `x` of the list, and the elementary symmetric functions of the list
are the coefficients of `p` divided by the highest one, with alternating signs.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same coeff linear rootProduct withMultiplicity totalMultiplicity)
open CommRingOps (Divides)
open Polynomial (Expr prove e0)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval.Sequence (IsDyadic Overlap RealNumber)
open RatioInterval.Sequence.RealNumber (ofRatio ring ringLaws ofRatio_isHom ofRatio_injective
  Equal)

/-! ### The list of real roots with multiplicities -/

/-- The pairs of the real root in an interval and its multiplicity, for a list of intervals in
which bisection gives real numbers. -/
def rootPairs (p : List FiniteRatio) (L : List RatioInterval) :
    (∀ I, List.Mem I L → IsDyadic (realRoot p I)) → List (Prod RealNumber Nat) :=
  List.rec (motive := fun L => (∀ I, List.Mem I L → IsDyadic (realRoot p I)) →
      List (Prod RealNumber Nat))
    (fun _ => List.nil)
    (fun I L rest h => List.cons (Prod.mk ⟨realRoot p I, h I (List.Mem.head L)⟩ (multiplicity p I))
      (rest (fun J m => h J (List.Mem.tail I m)))) L

/-- The different real roots of a nonzero polynomial in increasing order, each with its
multiplicity. -/
def rootsWithMultiplicity (p : List FiniteRatio) (hp : Not (Same ratios p List.nil)) :
    List (Prod RealNumber Nat) :=
  rootPairs p (realRoots p hp) (fun _ m => (hasMultiplicity_realRoot hp m).isDyadic)

/-- The real roots of a nonzero polynomial in increasing order, each repeated by its
multiplicity. -/
def repeatedRoots (p : List FiniteRatio) (hp : Not (Same ratios p List.nil)) : List RealNumber :=
  withMultiplicity (rootsWithMultiplicity p hp)

/-- The pairs come from the intervals of the list. -/
theorem mem_rootPairs {p : List FiniteRatio} {L : List RatioInterval}
    (h : ∀ I, List.Mem I L → IsDyadic (realRoot p I)) {a : Prod RealNumber Nat} :
    Iff (List.Mem a (rootPairs p L h)) (Exists (fun I => And (List.Mem I L)
      (And (Eq a.fst.val (realRoot p I)) (Eq a.snd (multiplicity p I))))) :=
  List.rec (motive := fun L => ∀ h : (∀ I, List.Mem I L → IsDyadic (realRoot p I)),
      Iff (List.Mem a (rootPairs p L h)) (Exists (fun I => And (List.Mem I L)
        (And (Eq a.fst.val (realRoot p I)) (Eq a.snd (multiplicity p I))))))
    (fun _ => Iff.intro (fun m => False.elim (List.not_mem_nil m))
      (fun e => e.elim (fun _ m => False.elim (List.not_mem_nil m.left))))
    (fun I L ih h =>
      let first : Prod RealNumber Nat :=
        Prod.mk ⟨realRoot p I, h I (List.Mem.head L)⟩ (multiplicity p I)
      Iff.intro
        (fun m => (List.mem_cons.mp m).elim
          (fun e => ⟨I, List.Mem.head L, congrArg (fun b : Prod RealNumber Nat => b.fst.val) e,
            congrArg (fun b : Prod RealNumber Nat => b.snd) e⟩)
          (fun m => ((ih _).mp m).elim (fun J g => ⟨J, List.Mem.tail I g.left, g.right⟩)))
        (fun e => e.elim (fun J g => (List.mem_cons.mp g.left).elim
          (fun q => List.mem_cons.mpr (Or.inl (show Eq a first from
            have l : Eq a.fst first.fst :=
              Subtype.ext (g.right.left.trans (congrArg (realRoot p) q))
            have r : Eq a.snd first.snd := g.right.right.trans (congrArg (multiplicity p) q)
            Eq.subst (motive := fun n => Eq a (Prod.mk first.fst n)) r
              (Eq.subst (motive := fun x => Eq a (Prod.mk x a.snd)) l rfl))))
          (fun m => List.Mem.tail first ((ih _).mpr ⟨J, m, g.right⟩))))) L h

/-- The sum of the multiplicities of the pairs is the sum over the intervals. -/
theorem totalMultiplicity_rootPairs {p : List FiniteRatio} (L : List RatioInterval)
    (h : ∀ I, List.Mem I L → IsDyadic (realRoot p I)) :
    Eq (totalMultiplicity (rootPairs p L h)) (total (multiplicity p) L) :=
  List.rec (motive := fun L => ∀ h : (∀ I, List.Mem I L → IsDyadic (realRoot p I)),
      Eq (totalMultiplicity (rootPairs p L h)) (total (multiplicity p) L))
    (fun _ => rfl) (fun I _ ih _ => congrArg (Nat.add (multiplicity p I)) (ih _)) L h

/-- The difference of two real numbers whose intervals at the level one do not meet is a unit. -/
private theorem unit_of_apart {x y : RealNumber}
    (l : Lt (x.val Nat.zero.succ).upper (y.val Nat.zero.succ).lower) :
    ring.Divides (ring.sub x y) ring.one :=
  have away : RatioInterval.AvoidsZero ((ring.sub x y).val Nat.zero) := Or.inr
    (have up : Lt ((ring.sub x y).val Nat.zero).upper zero :=
      FiniteRatio.lt_congr (FiniteRatio.neg_sub _ _) FiniteRatio.neg_zero
        (FiniteRatio.neg_lt_neg (FiniteRatio.sub_pos_iff.mpr l))
     And.intro (FiniteRatio.lt_of_le_of_lt ((ring.sub x y).property.ordered Nat.zero) up) up)
  ⟨(ring.sub x y).inv Nat.zero away,
    ringLaws.symm (RatioInterval.Sequence.RealNumber.mul_inv (ring.sub x y) Nat.zero away)⟩

/-- The differences of any two members are units. -/
def Apart (L : List (Prod RealNumber Nat)) : Prop :=
  List.Pairwise (fun a b : Prod RealNumber Nat =>
    ring.Divides (ring.sub a.fst b.fst) ring.one) L

/-- Every interval of an earlier member lies strictly to the left of every interval of a later
one. -/
def Increasing (L : List (Prod RealNumber Nat)) : Prop :=
  List.Pairwise (fun a b : Prod RealNumber Nat =>
    ∀ j k, Lt (a.fst.val j).upper (b.fst.val k).lower) L

private theorem rootPairs_increasing {p : List FiniteRatio} {L : List RatioInterval}
    (ascending : Ascending L) : (∀ I, List.Mem I L → ∀ k, RatioInterval.Inside
      (realRoot p I k) I) → ∀ h : (∀ I, List.Mem I L → IsDyadic (realRoot p I)),
      Increasing (rootPairs p L h) :=
  List.Pairwise.rec (motive := fun L _ => (∀ I, List.Mem I L → ∀ k, RatioInterval.Inside
        (realRoot p I k) I) → ∀ h : (∀ I, List.Mem I L → IsDyadic (realRoot p I)),
      Increasing (rootPairs p L h))
    (fun _ _ => List.Pairwise.nil)
    (fun {I L} first _ ih inside h =>
      let h' := fun J (m : List.Mem J L) => h J (List.Mem.tail I m)
      let a : Prod RealNumber Nat :=
        Prod.mk ⟨realRoot p I, h I (List.Mem.head L)⟩ (multiplicity p I)
      List.Pairwise.cons (a := a) (l := rootPairs p L h')
        (fun (_ : Prod RealNumber Nat) m => ((mem_rootPairs h').mp m).elim (fun J g j k =>
          FiniteRatio.lt_of_le_of_lt (inside I (List.Mem.head L) j).right
            (FiniteRatio.lt_of_lt_of_le (first J g.left)
              (Eq.subst (motive := fun y : Nat → RatioInterval => RatioInterval.Inside (y k) J)
                g.right.left.symm (inside J (List.Mem.tail I g.left) k)).left)))
        (ih (fun J m => inside J (List.Mem.tail I m)) h')) ascending

/-- The differences of any two members of an increasing list are units. -/
theorem Increasing.apart {L : List (Prod RealNumber Nat)} (h : Increasing L) : Apart L :=
  List.Pairwise.rec (R := fun a b : Prod RealNumber Nat =>
      ∀ j k, Lt (a.fst.val j).upper (b.fst.val k).lower)
    (motive := fun L _ => Apart L) List.Pairwise.nil
    (fun first _ ih => List.Pairwise.cons
      (fun (b : Prod RealNumber Nat) m => unit_of_apart (first b m Nat.zero.succ Nat.zero.succ))
      ih) h

/-! ### Factorization -/

variable {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
include hp

/-- The pairs of a real root and its multiplicity: each comes from an interval of `realRoots p`. -/
theorem mem_rootsWithMultiplicity {a : Prod RealNumber Nat} :
    Iff (List.Mem a (rootsWithMultiplicity p hp)) (Exists (fun I => And
      (List.Mem I (realRoots p hp))
      (And (Eq a.fst.val (realRoot p I)) (Eq a.snd (multiplicity p I))))) := mem_rootPairs _

/-- The number of real roots counted with multiplicity is the sum of the multiplicities. -/
theorem length_repeatedRoots :
    Eq (repeatedRoots p hp).length (total (multiplicity p) (realRoots p hp)) :=
  (CoeffList.length_withMultiplicity (rootsWithMultiplicity p hp)).trans
    (totalMultiplicity_rootPairs (realRoots p hp) _)

/-- The second entry of each pair is the multiplicity of the first one as a zero of `p`. -/
theorem hasMultiplicity_of_mem {a : Prod RealNumber Nat}
    (m : List.Mem a (rootsWithMultiplicity p hp)) : HasMultiplicity p a.fst.val a.snd :=
  ((mem_rootsWithMultiplicity hp).mp m).elim (fun _ g =>
    Eq.subst (motive := fun x => HasMultiplicity p x a.snd) g.right.left.symm
      (Eq.subst (motive := HasMultiplicity p _) g.right.right.symm
        (hasMultiplicity_realRoot hp g.left)))

/-- The list is in increasing order: every interval of an earlier root lies strictly to the left of
every interval of a later one. -/
theorem increasing_rootsWithMultiplicity : Increasing (rootsWithMultiplicity p hp) :=
  rootPairs_increasing (realRoots_ascending hp)
    (fun _ m => (realRoots_root_unique hp m).left.right) _

/-- The product of the factors `X - x` over the real roots `x`, repeated by their multiplicities,
divides `p` over the real numbers. -/
theorem rootProduct_divides_toReal :
    realPolynomials.Divides (rootProduct ring (repeatedRoots p hp)) (toReal p) :=
  CoeffList.rootProduct_divides ringLaws
    (increasing_rootsWithMultiplicity hp).apart
    (fun _ m => (hasMultiplicity_of_mem hp m).divides.left)

omit hp in
private theorem toReal_above {k : Nat} (l : Nat.lt (degree p) k) :
    Equal (coeff ring.toCommSemiringOps (toReal p) k) ring.zero :=
  ringLaws.trans (CoeffList.coeff_map ringLaws.toCommSemiringLaws ofRatio_isHom p k)
    (ofRatio_isHom.congr (CoeffList.coeff_eq_zero_of_size_le ratiosLaws fieldTest
      (Nat.rec (motive := fun n => Nat.lt (Nat.pred n) k → Nat.le n k) (fun _ => Nat.zero_le k)
        (fun _ _ l => l) (size p) l)))

/-- **Polynomials with only real roots.** If the multiplicities of the computed real roots add up to
the degree of `p`, then over the real numbers `p` is its coefficient of highest degree times the
product of the factors `X - x` over the real roots `x`, repeated by their multiplicities. -/
theorem eqv_rootProduct_repeatedRoots
    (all : Eq (total (multiplicity p) (realRoots p hp)) (degree p)) :
    realPolynomials.eqv (toReal p) (realPolynomials.mul
      (CoeffList.C (ofRatio (coeff ratios p (degree p))))
      (rootProduct ring (repeatedRoots p hp))) :=
  have n := (length_repeatedRoots hp).trans all
  have l := realPolynomialsLaws
  l.trans (CoeffList.IsMonic.eqv_of_divides ringLaws
      (Eq.subst (motive := CoeffList.IsMonic ring _) n
        (CoeffList.isMonic_rootProduct ringLaws (repeatedRoots p hp)))
      (rootProduct_divides_toReal hp) (fun _ => toReal_above))
    (l.mul_congr ((CoeffList.C_isRingHom ringLaws).congr
      (CoeffList.coeff_map ringLaws.toCommSemiringLaws ofRatio_isHom p (degree p))) (l.refl _))

/-- If `p` is a constant times a product of linear factors over the real numbers, the
multiplicities of the computed real roots add up to the degree of `p`. -/
theorem total_multiplicity_eq_degree_of_split {a : RealNumber} {K : List RealNumber}
    (h : realPolynomials.eqv (toReal p)
      (realPolynomials.mul (CoeffList.C a) (rootProduct ring K))) :
    Eq (total (multiplicity p) (realRoots p hp)) (degree p) :=
  let s := ringLaws.toCommSemiringLaws
  have l := realPolynomialsLaws
  have divides : realPolynomials.Divides (rootProduct ring K) (toReal p) :=
    ⟨CoeffList.C a, l.trans h (l.mul_comm _ _)⟩
  have above (k : Nat) (big : Nat.lt K.length k) : Equivalent (coeff ratios p k) zero :=
    ofRatio_injective (ringLaws.trans
      (ringLaws.symm (CoeffList.coeff_map s ofRatio_isHom p k))
      (ringLaws.trans (h k) (CoeffList.coeff_mul_eq_zero s (m := Nat.zero) (n := K.length)
        (fun k => Nat.rec (motive := fun k => Nat.lt Nat.zero k →
            Equal (coeff ring.toCommSemiringOps (CoeffList.C a) k) ring.zero)
          (fun l => False.elim (Nat.lt_irrefl _ l)) (fun _ _ _ => ringLaws.refl _) k)
        (CoeffList.isMonic_rootProduct ringLaws K).above
        (Eq.subst (motive := fun n => Nat.lt n k) (Nat.zero_add K.length).symm big))))
  have degree_le : Nat.le (degree p) K.length := (Nat.lt_or_ge K.length (degree p)).elim
    (fun big => False.elim (CoeffList.coeff_ne_zero_of_size ratiosLaws fieldTest
      (CoeffList.size_eq_succ_pred ratiosLaws fieldTest hp) (above (degree p) big)))
    (fun le => le)
  have length_le : Nat.le K.length (totalMultiplicity (rootsWithMultiplicity p hp)) :=
    CoeffList.length_le_totalMultiplicity ringLaws K (toReal p) (rootsWithMultiplicity p hp) divides
      (fun c m =>
        have root : IsRoot p c.val :=
          ((linear_pow_divides_toReal_iff p c Nat.zero.succ).mp
            (Divides.trans l (Divides.of_eqv l (l.mul_one (linear ring c)))
              (Divides.trans l (CoeffList.linear_divides_rootProduct ringLaws m) divides))
            Nat.zero (Nat.lt_succ_self Nat.zero)).of_same (CoeffList.hasse_zero ratiosLaws p)
        (root.exists_unique_realRoots hp).elim (fun I hI =>
          have d := (hasMultiplicity_realRoot hp hI.left).isDyadic
          ⟨Prod.mk ⟨realRoot p I, d⟩ (multiplicity p I),
            (mem_rootsWithMultiplicity hp).mpr ⟨I, hI.left, rfl, rfl⟩, hI.right.right.left⟩))
      (fun _ m => (hasMultiplicity_of_mem hp m).divides.right)
  Nat.le_antisymm (total_multiplicity_le_degree hp) (Nat.le_trans degree_le
    (Eq.subst (motive := Nat.le K.length) (totalMultiplicity_rootPairs (realRoots p hp) _)
      length_le))

/-- **When all roots are real.** The multiplicities of the computed real roots of `p` add up to its
degree exactly when `p` is a constant times a product of linear factors over the real numbers. -/
theorem total_multiplicity_eq_degree_iff :
    Iff (Eq (total (multiplicity p) (realRoots p hp)) (degree p))
      (Exists (fun a => Exists (fun K => realPolynomials.eqv (toReal p)
        (realPolynomials.mul (CoeffList.C a) (rootProduct ring K))))) :=
  Iff.intro (fun all => ⟨_, _, eqv_rootProduct_repeatedRoots hp all⟩)
    (fun h => h.elim (fun _ h => h.elim (fun _ h => total_multiplicity_eq_degree_of_split hp h)))

/-! ### Coefficients -/

omit hp in
private theorem ofRatio_sign (j : Nat) : Equal (ofRatio (ratios.pow one.neg j))
    (ring.toCommSemiringOps.pow (ring.neg ring.one) j) :=
  Nat.rec (motive := fun j => Equal (ofRatio (ratios.pow one.neg j))
      (ring.toCommSemiringOps.pow (ring.neg ring.one) j)) (ringLaws.refl ring.one)
    (fun j ih => ringLaws.trans (ofRatio_isHom.map_mul one.neg (ratios.pow one.neg j))
      (ringLaws.mul_congr
        (ofRatio_isHom.map_neg (r := rationalRing) rationalRingLaws ringLaws one) ih)) j

/-- **Sums over the roots.** If all roots of `p` are real, the elementary symmetric function of
degree `j` of the computed real roots, repeated by their multiplicities, is `(-1) ^ j` times the
coefficient of `p` of degree `n - j` divided by the coefficient of the highest degree `n`. -/
theorem elementarySymmetric_repeatedRoots
    (all : Eq (total (multiplicity p) (realRoots p hp)) (degree p)) {k j : Nat}
    (e : Eq (k.add j) (degree p)) :
    Equal (CoeffList.elementarySymmetric ring (repeatedRoots p hp) j)
      (ofRatio ((ratios.pow one.neg j).mul
        ((coeff ratios p k).mul (coeff ratios p (degree p)).inv))) :=
  let top := coeff ratios p (degree p)
  have hom := ofRatio_isHom
  have inverse : Equal (ring.mul (ofRatio top) (ofRatio top.inv)) ring.one :=
    ringLaws.trans (ringLaws.symm (hom.map_mul top top.inv))
      (hom.congr (FiniteRatio.mul_inv_cancel_of_ne (CoeffList.coeff_ne_zero_of_size ratiosLaws
        fieldTest (CoeffList.size_eq_succ_pred ratiosLaws fieldTest hp))))
  ringLaws.trans (CoeffList.elementarySymmetric_of_eqv_rootProduct ringLaws
      (eqv_rootProduct_repeatedRoots hp all) inverse
      (e.trans ((length_repeatedRoots hp).trans all).symm))
    (ringLaws.symm (ringLaws.trans (hom.map_mul (ratios.pow one.neg j) _)
      (ringLaws.mul_congr (ofRatio_sign j) (ringLaws.trans (hom.map_mul (coeff ratios p k) top.inv)
        (ringLaws.mul_congr (ringLaws.symm
          (CoeffList.coeff_map ringLaws.toCommSemiringLaws hom p k)) (ringLaws.refl _))))))

/-- **The sum of the roots.** If all roots of `p` are real and its degree is `k + 1`, the sum of the
computed real roots, each times its multiplicity, is minus the coefficient of degree `k` divided by
the one of degree `k + 1`. -/
theorem weightedSum_realRoots
    (all : Eq (total (multiplicity p) (realRoots p hp)) (degree p)) {k : Nat}
    (e : Eq (degree p) k.succ) :
    Equal (CoeffList.weightedSum ring (rootsWithMultiplicity p hp))
      (ofRatio ((coeff ratios p k).mul (coeff ratios p k.succ).inv).neg) :=
  have h := elementarySymmetric_repeatedRoots hp all (k := k) (j := Nat.zero.succ) e.symm
  ringLaws.trans (ringLaws.symm (ringLaws.trans
      (CoeffList.elementarySymmetric_one ringLaws (repeatedRoots p hp))
      (CoeffList.memberSum_withMultiplicity ringLaws (rootsWithMultiplicity p hp))))
    (ringLaws.trans h (Eq.subst (motive := fun n => Equal (ofRatio ((ratios.pow one.neg
        Nat.zero.succ).mul ((coeff ratios p k).mul (coeff ratios p n).inv)))
      (ofRatio ((coeff ratios p k).mul (coeff ratios p k.succ).inv).neg)) e.symm
      (ofRatio_isHom.congr (prove rationalRing rationalRingLaws
        (.cons ((coeff ratios p k).mul (coeff ratios p k.succ).inv) (.nil rationalRing))
        ((Expr.one.neg.mul .one).mul e0)
        e0.neg rfl))))

/-- **The product of the roots.** If all roots of `p` are real, the product of the computed real
roots, repeated by their multiplicities, is `(-1) ^ n` times the constant coefficient divided by the
coefficient of the highest degree `n`. -/
theorem memberProduct_repeatedRoots
    (all : Eq (total (multiplicity p) (realRoots p hp)) (degree p)) :
    Equal (CoeffList.memberProduct ring (repeatedRoots p hp)) (ofRatio ((ratios.pow one.neg
      (degree p)).mul ((coeff ratios p Nat.zero).mul (coeff ratios p (degree p)).inv))) :=
  have n := (length_repeatedRoots hp).trans all
  ringLaws.trans (ringLaws.symm
      (CoeffList.elementarySymmetric_length ringLaws (repeatedRoots p hp)))
    (Eq.subst (motive := fun j => Equal (CoeffList.elementarySymmetric ring (repeatedRoots p hp) j)
        (ofRatio ((ratios.pow one.neg (degree p)).mul
          ((coeff ratios p Nat.zero).mul (coeff ratios p (degree p)).inv)))) n.symm
      (elementarySymmetric_repeatedRoots hp all (Nat.zero_add (degree p))))

end Omega.RatioPolynomial

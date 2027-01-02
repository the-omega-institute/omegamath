/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial.MapProduct
public import OmegaMath.Arithmetic.RootIsolation.RealFactorization
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.RootFamily

/-!
Omega original.

Polynomials with rational coefficients that are products of linear factors over the real numbers.
If a polynomial `f` has as many different real roots as its degree, then every nonzero divisor of a
power of `f` is such a product, and the multiplicities of its computed real roots add up to its
degree.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same C rootProduct)
open CommRingOps (Divides)
open Polynomial (Expr prove e0 e1 e2 e3)
open RatioInterval.Sequence (IsDyadic Overlap RealNumber overlap_symm overlap_trans)
open RatioInterval.Sequence.RealNumber (ofRatio ring ringLaws ofRatio_isHom)

/-- Over the real numbers the polynomial `p` is a constant times a product of linear factors. -/
def SplitsOverReals (p : List FiniteRatio) : Prop :=
  Exists (fun a => Exists (fun K => realPolynomials.eqv (toReal p)
    (realPolynomials.mul (C a) (rootProduct ring K))))

/-- A nonzero polynomial splits over the real numbers exactly when the multiplicities of its
computed real roots add up to its degree. -/
theorem splitsOverReals_iff {p : List FiniteRatio} (hp : Not (Same ratios p List.nil)) :
    Iff (SplitsOverReals p) (Eq (total (multiplicity p) (realRoots p hp)) (degree p)) :=
  ⟨(total_multiplicity_eq_degree_iff hp).mpr, (total_multiplicity_eq_degree_iff hp).mp⟩

/-! ### Products -/

/-- The product of the linear factors for two lists, one after the other, is the product of the
products for the two lists. -/
theorem rootProduct_append (K L : List RealNumber) :
    realPolynomials.eqv (rootProduct ring (List.append K L))
      (realPolynomials.mul (rootProduct ring K) (rootProduct ring L)) :=
  let P := realPolynomialsLaws
  List.rec (motive := fun K => realPolynomials.eqv (rootProduct ring (List.append K L))
      (realPolynomials.mul (rootProduct ring K) (rootProduct ring L))) (P.symm (P.one_mul _))
    (fun _ _ ih => P.trans (P.mul_congr (P.refl _) ih) (P.symm (P.mul_assoc _ _ _))) K

/-- Splitting depends only on the polynomial. -/
theorem SplitsOverReals.congr {p q : List FiniteRatio} (e : Same ratios p q)
    (h : SplitsOverReals p) : SplitsOverReals q :=
  h.elim (fun a h => h.elim (fun K h => ⟨a, K, realPolynomialsLaws.trans (realPolynomialsLaws.symm
    (CoeffList.map_congr ringLaws.toCommSemiringLaws ofRatio_isHom e)) h⟩))

/-- A constant splits. -/
theorem SplitsOverReals.constant (c : FiniteRatio) : SplitsOverReals (C c) :=
  ⟨ofRatio c, List.nil, realPolynomialsLaws.symm (realPolynomialsLaws.mul_one _)⟩

/-- A product of two polynomials that split splits. -/
theorem SplitsOverReals.mul {p q : List FiniteRatio} (h : SplitsOverReals p)
    (g : SplitsOverReals q) : SplitsOverReals (polynomials.mul p q) :=
  let P := realPolynomialsLaws
  h.elim (fun a h => h.elim (fun K h => g.elim (fun b g => g.elim (fun L g =>
    ⟨ring.mul a b, List.append K L, P.trans
      (CoeffList.map_mul ratiosLaws ringLaws.toCommSemiringLaws ofRatio_isHom p q)
      (P.trans (P.mul_congr h g) (P.trans
        (prove realPolynomials P (.cons (C a) (.cons (rootProduct ring K) (.cons (C b)
            (.cons (rootProduct ring L) (.nil realPolynomials)))))
          ((e0.mul e1).mul (e2.mul e3)) ((e0.mul e2).mul (e1.mul e3)) rfl)
        (P.mul_congr (P.symm ((CoeffList.C_isRingHom ringLaws).map_mul a b))
          (P.symm (rootProduct_append K L)))))⟩))))

/-- A power of a polynomial that splits splits. -/
theorem SplitsOverReals.pow {p : List FiniteRatio} (h : SplitsOverReals p) (n : Nat) :
    SplitsOverReals (polynomials.toCommSemiringOps.pow p n) :=
  Nat.rec (motive := fun n => SplitsOverReals (polynomials.toCommSemiringOps.pow p n))
    (SplitsOverReals.constant FiniteRatio.one) (fun _ ih => h.mul ih) n

/-! ### Different real roots -/

/-- If a nonzero polynomial has as many different real roots as its degree, then it splits. -/
theorem splitsOverReals_of_length {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    (all : Eq (realRoots p hp).length (degree p)) : SplitsOverReals p :=
  have count : ∀ L : List RatioInterval, (∀ I, List.Mem I L → Nat.lt Nat.zero (multiplicity p I)) →
      Nat.le L.length (total (multiplicity p) L) := fun L =>
    List.rec (motive := fun L => (∀ I, List.Mem I L → Nat.lt Nat.zero (multiplicity p I)) →
        Nat.le L.length (total (multiplicity p) L)) (fun _ => Nat.le_refl _)
      (fun I L ih h => Eq.subst (motive := fun t => Nat.le t (total (multiplicity p)
          (List.cons I L))) (Nat.succ_add Nat.zero L.length |>.trans
            (congrArg Nat.succ (Nat.zero_add L.length)))
        (Nat.add_le_add (h I (List.Mem.head L)) (ih (fun J m => h J (List.Mem.tail I m))))) L
  (splitsOverReals_iff hp).mpr (Nat.le_antisymm (total_multiplicity_le_degree hp)
    (Eq.subst (motive := fun d => Nat.le d (total (multiplicity p) (realRoots p hp))) all
      (count _ (fun _ m => (hasMultiplicity_realRoot hp m).isRoot_iff.mp
        (realRoots_root_unique hp m).left.left))))

/-- If a polynomial has as many different real roots as its degree, then so has every divisor. -/
theorem length_realRoots_of_divides {f g : List FiniteRatio} (hf : Not (Same ratios f List.nil))
    (all : Eq (realRoots f hf).length (degree f)) (d : polynomials.Divides g f)
    (hg : Not (Same ratios g List.nil)) : Eq (realRoots g hg).length (degree g) :=
  let P := polynomialsLaws
  d.elim (fun h e =>
    have hh : Not (Same ratios h List.nil) := fun z =>
      have empty : Same ratios polynomials.zero List.nil := CoeffList.C_zero ratiosLaws
      hf (P.trans e (P.trans (P.mul_congr (P.refl g) (P.trans z (P.symm empty)))
        (P.trans (P.mul_zero g) empty)))
    let Y := List.map (realRoot f) (realRoots f hf)
    let G := List.map (realRoot g) (realRoots g hg)
    let H := List.map (realRoot h) (realRoots h hh)
    have rf := isRootList_realRoots hf
    have rg := isRootList_realRoots hg
    have rh := isRootList_realRoots hh
    have cover : ∀ y, List.Mem y Y → Exists (fun b => And (List.Mem b (List.append G H))
        (And (IsDyadic y) (And (IsDyadic b) (Overlap y b)))) := fun y m =>
      have hy := rf.root y m
      (isRoot_mul_iff.mp (hy.of_same e)).elim
        (fun r => (rg.complete y r).elim (fun b hb => ⟨b, List.mem_append.mpr (Or.inl hb.left),
          hy.isDyadic, (rg.root b hb.left).isDyadic, hb.right⟩))
        (fun r => (rh.complete y r).elim (fun b hb => ⟨b, List.mem_append.mpr (Or.inr hb.left),
          hy.isDyadic, (rh.root b hb.left).isDyadic, hb.right⟩))
    have bound : Nat.le Y.length (List.append G H).length :=
      length_le_of_cover (fun _ => RatioInterval.point FiniteRatio.zero) cover rf.distinct
        (fun _ _ _ _ hy hz apart => apart (overlap_trans hy.left.nested hy.right.left.rate
          hz.left.nested hy.right.right (overlap_symm hz.right.right)))
    have total : Nat.le ((degree g).add (degree h))
        ((realRoots g hg).length.add (degree h)) :=
      have parts : Eq (List.append G H).length
          ((realRoots g hg).length.add (realRoots h hh).length) :=
        List.length_append.trans (Eq.map₂ Nat.add (List.length_map _) (List.length_map _))
      have degrees : Eq (degree f) ((degree g).add (degree h)) :=
        (FieldPolynomial.degree_congr fieldTest rationalFieldLaws e).trans
          (FieldPolynomial.degree_mul fieldTest rationalFieldLaws hg hh)
      Nat.le_trans (Nat.le_of_eq (degrees.symm.trans (all.symm.trans (List.length_map _).symm)))
        (Nat.le_trans bound (Nat.le_trans (Nat.le_of_eq parts)
          (Nat.add_le_add_left (length_realRoots_le_degree hh) _)))
    Nat.le_antisymm (length_realRoots_le_degree hg) (Nat.le_of_add_le_add_right total))

/-- **Divisors of powers.** If a polynomial `f` has as many different real roots as its degree, then
every nonzero divisor `p` of a power of `f` splits over the real numbers, so the multiplicities of
its computed real roots add up to its degree. -/
theorem total_multiplicity_eq_degree_of_divides_pow {f p : List FiniteRatio}
    (hf : Not (Same ratios f List.nil)) (all : Eq (realRoots f hf).length (degree f))
    (hp : Not (Same ratios p List.nil)) {k : Nat}
    (d : polynomials.Divides p (polynomials.toCommSemiringOps.pow f k)) :
    Eq (total (multiplicity p) (realRoots p hp)) (degree p) :=
  let P := polynomialsLaws
  let L := rationalFieldLaws
  have parts := isSeparableDecomposition hp
  have factor : ∀ i, polynomials.Divides (separableFactor p i) f := fun i =>
    FieldPolynomial.Separable.divides_of_divides_power fieldTest L (parts.separable_entry L i)
      (Divides.trans P (Divides.trans P (FieldPolynomial.entry_divides_product L _ i)
        (Divides.trans P (Divides.of_eqv P (FieldPolynomial.product_separableParts fieldTest L
          torsionFree hp)) (separablePart_divides p))) d)
  have splits : ∀ i, SplitsOverReals (separableFactor p i) := fun i =>
    have ne : Not (Same ratios (separableFactor p i) List.nil) := fun z =>
      (factor i).elim (fun c e =>
        have empty : Same ratios polynomials.zero List.nil := CoeffList.C_zero ratiosLaws
        hf (P.trans e (P.trans (P.mul_congr (P.trans z (P.symm empty)) (P.refl c))
          (P.trans (P.zero_mul c) empty))))
    splitsOverReals_of_length ne (length_realRoots_of_divides hf all (factor i) ne)
  have product : ∀ (M : List (List FiniteRatio)) (n : Nat),
      (∀ i, SplitsOverReals (FieldPolynomial.entry rationalField M i)) →
        SplitsOverReals (powerProduct M n) := fun M =>
    List.rec (motive := fun M => ∀ n : Nat,
        (∀ i, SplitsOverReals (FieldPolynomial.entry rationalField M i)) →
          SplitsOverReals (powerProduct M n))
      (fun _ _ => SplitsOverReals.constant FiniteRatio.one)
      (fun _ _ ih n h => ((h Nat.zero).pow n).mul (ih n.succ (fun i => h i.succ))) M
  (splitsOverReals_iff hp).mp (SplitsOverReals.congr (P.symm (eqv_powerProduct hp))
    ((SplitsOverReals.constant _).mul (product _ _ splits)))

end Omega.RatioPolynomial

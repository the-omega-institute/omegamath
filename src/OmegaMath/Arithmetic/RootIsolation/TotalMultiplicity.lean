/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Multiplicity

/-!
Omega original.

The multiplicities of the different real roots of a nonzero polynomial with rational coefficients
add up to at most the degree.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace FieldPolynomial

open CoeffList (C size lead)

variable {A : Type} {relation : A → A → Prop} {f : FieldOps A relation}
variable (t : f.semiring.ZeroTest) (law : f.Laws)

/-- The degree of a polynomial, and zero for the zero polynomial. -/
def degree (p : List A) : Nat := Nat.pred (size t p)

include law

/-- The degree of a product of nonzero polynomials is the sum of the degrees. -/
theorem degree_mul {p q : List A} (hp : Not (f.poly.eqv p List.nil))
    (hq : Not (f.poly.eqv q List.nil)) :
    Eq (degree t (f.poly.mul p q)) ((degree t p).add (degree t q)) :=
  congrArg Nat.pred (CoeffList.size_mul law.semiring t (law.noZeroDivisors t)
    (CoeffList.size_eq_succ_pred law.semiring t hp) (CoeffList.size_eq_succ_pred law.semiring t hq))

/-- The degree depends only on the polynomial. -/
theorem degree_congr {p q : List A} (h : f.poly.eqv p q) : Eq (degree t p) (degree t q) :=
  congrArg Nat.pred (CoeffList.size_congr law.semiring t h)

/-- The degree of a power of a nonzero polynomial is the multiple of the degree. -/
theorem degree_power {q : List A} (hq : Not (f.poly.eqv q List.nil)) (n : Nat) :
    And (Not (f.poly.eqv (power f q n) List.nil))
      (Eq (degree t (power f q n)) ((degree t q).mul n)) :=
  Nat.rec (motive := fun n => And (Not (f.poly.eqv (power f q n) List.nil))
      (Eq (degree t (power f q n)) ((degree t q).mul n)))
    (And.intro (one_ne_zero law) (congrArg Nat.pred (size_one t law)))
    (fun n ih => And.intro (mul_ne_zero t law hq ih.left)
      ((degree_mul t law hq ih.left).trans
        ((congrArg (Nat.add (degree t q)) ih.right).trans
          (Nat.add_comm (degree t q) ((degree t q).mul n))))) n

end FieldPolynomial

namespace RatioPolynomial

open FiniteRatio (Le Lt Equivalent zero)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)
open CoeffList (Same coeff)

/-- The degree of a polynomial, and zero for the zero polynomial. -/
abbrev degree (p : List FiniteRatio) : Nat := FieldPolynomial.degree fieldTest p

private theorem leading_position (p : List FiniteRatio) :
    Exists (fun n => And (Equivalent (coeff ratios p n) (leading p))
      (∀ k, Nat.lt n k → Equivalent (coeff ratios p k) zero)) :=
  List.rec (motive := fun p => Exists (fun n => And (Equivalent (coeff ratios p n) (leading p))
      (∀ k, Nat.lt n k → Equivalent (coeff ratios p k) zero)))
    ⟨Nat.zero, equivalent_refl zero, fun _ _ => equivalent_refl zero⟩
    (fun a q ih => ifZero_elim (leading q) (fun c => Exists (fun n =>
        And (Equivalent (coeff ratios (List.cons a q) n) c)
          (∀ k, Nat.lt n k → Equivalent (coeff ratios (List.cons a q) k) zero)))
      (fun z => ⟨Nat.zero, equivalent_refl a, fun k => Nat.rec
        (motive := fun k => Nat.lt Nat.zero k → Equivalent (coeff ratios (List.cons a q) k) zero)
        (fun l => False.elim (Nat.lt_irrefl Nat.zero l))
        (fun k _ _ => (leading_eq_zero_iff q).mp z k) k⟩)
      (fun _ => ih.elim (fun n hn => ⟨n.succ, hn.left, fun k => Nat.rec
        (motive := fun k => Nat.lt n.succ k → Equivalent (coeff ratios (List.cons a q) k) zero)
        (fun l => False.elim (Nat.not_succ_le_zero n.succ l))
        (fun k _ l => hn.right k (Nat.lt_of_succ_lt_succ l)) k⟩))) p

/-- The leading coefficient in Cauchy's bound is the highest coefficient. -/
theorem leading_eqv_lead (p : List FiniteRatio) : Equivalent (leading p) (lead p) :=
  (leading_position p).elim (fun _ hn => (FiniteRatio.equivalent_or_not (leading p) zero).elim
    (fun z => equivalent_trans z (equivalent_symm (equivalent_trans
      (CoeffList.lead_eqv ratiosLaws fieldTest p) ((leading_eq_zero_iff p).mp z _))))
    (fun ne => equivalent_trans (equivalent_symm hn.left) (Eq.subst
      (motive := fun m => Equivalent (coeff ratios p (Nat.pred m)) (lead p))
      (CoeffList.size_eq_succ ratiosLaws fieldTest
        (fun z => ne (equivalent_trans (equivalent_symm hn.left) z)) hn.right)
      (equivalent_symm (CoeffList.lead_eqv ratiosLaws fieldTest p)))))

/-- The sum of the values of `g` over a list. -/
def total {B : Type u} (g : B → Nat) (L : List B) : Nat :=
  List.rec (motive := fun _ => Nat) Nat.zero (fun b _ rest => (g b).add rest) L

private theorem total_split (q : List FiniteRatio) (L : List (List FiniteRatio)) (n : Nat)
    (R : List RatioInterval) : Ascending R → Exists (fun P => Exists (fun N =>
      And (And (Ascending P) (∀ I, List.Mem I P →
          And (List.Mem I R) (StrictSignChange (value q) I)))
        (And (And (Ascending N) (∀ I, List.Mem I N → List.Mem I R))
          (Eq (total (fun I => firstChange (List.cons q L) I n) R)
            ((n.mul (List.length P)).add (total (fun I => firstChange L I n.succ) N)))))) :=
  List.rec (motive := fun R => Ascending R → Exists (fun P => Exists (fun N =>
      And (And (Ascending P) (∀ I, List.Mem I P →
          And (List.Mem I R) (StrictSignChange (value q) I)))
        (And (And (Ascending N) (∀ I, List.Mem I N → List.Mem I R))
          (Eq (total (fun I => firstChange (List.cons q L) I n) R)
            ((n.mul (List.length P)).add (total (fun I => firstChange L I n.succ) N)))))))
    (fun _ => ⟨List.nil, List.nil, And.intro
      (And.intro List.Pairwise.nil (fun _ m => False.elim (List.not_mem_nil m)))
      (And.intro (And.intro List.Pairwise.nil (fun _ m => m)) rfl)⟩)
    (fun I R ih o =>
      have first := List.pairwise_cons.mp o
      (ih first.right).elim (fun P h => h.elim (fun N h =>
        have hP := h.left
        have hN := h.right.left
        let rest := total (fun I => firstChange (List.cons q L) I n) R
        let later := total (fun I => firstChange L I n.succ) N
        ifPos_elim ((value q I.lower).mul (value q I.upper)).neg
          (fun s : Nat => Exists (fun P => Exists (fun N =>
            And (And (Ascending P) (∀ J, List.Mem J P →
                And (List.Mem J (List.cons I R)) (StrictSignChange (value q) J)))
              (And (And (Ascending N) (∀ J, List.Mem J N → List.Mem J (List.cons I R)))
                (Eq (s.add rest)
                  ((n.mul (List.length P)).add (total (fun I => firstChange L I n.succ) N)))))))
          (fun pos => ⟨List.cons I P, N, And.intro
            (And.intro (List.Pairwise.cons (fun J m => first.left J (hP.right J m).left) hP.left)
              (fun J m => (List.eq_or_mem_of_mem_cons m).elim
                (fun e => Eq.subst (motive := fun J => And (List.Mem J (List.cons I R))
                  (StrictSignChange (value q) J)) e.symm
                    (And.intro (List.Mem.head R) (strictSignChange_iff.mp pos)))
                (fun m => And.intro (List.Mem.tail I (hP.right J m).left) (hP.right J m).right)))
            (And.intro (And.intro hN.left (fun J m => List.Mem.tail I (hN.right J m)))
              ((congrArg (Nat.add n) h.right.right).trans
                ((Nat.add_assoc n (n.mul (List.length P)) later).symm.trans
                  (congrArg (fun s => Nat.add s later)
                    (Nat.add_comm n (n.mul (List.length P)))))))⟩)
          (fun _ => ⟨P, List.cons I N, And.intro
            (And.intro hP.left (fun J m => And.intro (List.Mem.tail I (hP.right J m).left)
              (hP.right J m).right))
            (And.intro (And.intro
                (List.Pairwise.cons (fun J m => first.left J (hN.right J m)) hN.left)
                (fun J m => (List.eq_or_mem_of_mem_cons m).elim
                  (fun e => Eq.subst (motive := fun J => List.Mem J (List.cons I R)) e.symm
                    (List.Mem.head R)) (fun m => List.Mem.tail I (hN.right J m))))
              ((congrArg (Nat.add (firstChange L I n.succ)) h.right.right).trans
                (Nat.add_left_comm (firstChange L I n.succ) (n.mul (List.length P)) later)))⟩))))
    R

private theorem total_firstChange_le (L : List (List FiniteRatio)) :
    (∀ i, Not (Same ratios (FieldPolynomial.entry rationalField L i) List.nil)) →
      ∀ (n : Nat) (R : List RatioInterval), Ascending R →
        (∀ I, List.Mem I R → RatioInterval.Ordered I) →
          And (Not (Same ratios (powerProduct L n) List.nil))
            (Nat.le (total (fun I => firstChange L I n) R) (degree (powerProduct L n))) :=
  List.rec (motive := fun L =>
      (∀ i, Not (Same ratios (FieldPolynomial.entry rationalField L i) List.nil)) →
        ∀ (n : Nat) (R : List RatioInterval), Ascending R →
          (∀ I, List.Mem I R → RatioInterval.Ordered I) →
            And (Not (Same ratios (powerProduct L n) List.nil))
              (Nat.le (total (fun I => firstChange L I n) R) (degree (powerProduct L n))))
    (fun _ n R _ _ => And.intro (FieldPolynomial.one_ne_zero rationalFieldLaws)
      (Eq.subst (motive := fun s => Nat.le s (degree (powerProduct List.nil n)))
        (List.rec (motive := fun R => Eq Nat.zero
            (total (fun I => firstChange List.nil I n) R)) rfl
          (fun _ _ ih => ih.trans (Nat.zero_add _).symm) R) (Nat.zero_le _)))
    (fun q L ih nonzero n R o ordered =>
      have power := FieldPolynomial.degree_power fieldTest rationalFieldLaws (nonzero Nat.zero) n
      (total_split q L n R o).elim (fun P h => h.elim (fun N h =>
        have later := ih (fun i => nonzero i.succ) n.succ N h.right.left.left
          (fun I m => ordered I (h.right.left.right I m))
        have few : Nat.le P.length (degree q) := Nat.le_of_succ_le_succ
          (Eq.subst (motive := Nat.le P.length.succ)
            (CoeffList.size_eq_succ_pred ratiosLaws fieldTest (nonzero Nat.zero))
            (length_lt_size (nonzero Nat.zero) (fun I m => And.intro
              (ordered I (h.left.right I m).left) (h.left.right I m).right) h.left.left))
        And.intro (FieldPolynomial.mul_ne_zero fieldTest rationalFieldLaws power.left later.left)
          (Eq.subst (motive := fun s => Nat.le s (degree (powerProduct (List.cons q L) n)))
            h.right.right.symm
            (Eq.subst (motive := Nat.le ((n.mul P.length).add
                (total (fun I => firstChange L I n.succ) N)))
              (FieldPolynomial.degree_mul fieldTest rationalFieldLaws power.left later.left).symm
              (Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left n few) (Nat.le_of_eq
                ((Nat.mul_comm n (degree q)).trans power.right.symm))) later.right)))))) L

/-- The degree of a nonzero polynomial is the sum `1 * deg q₁ + 2 * deg q₂ + ...` over its separable
decomposition: it is the degree of the product `q₁ q₂² ... qₙⁿ`. -/
theorem degree_eq_powerProduct {p : List FiniteRatio} (hp : Not (Same ratios p List.nil)) :
    Eq (degree p) (degree (powerProduct (separableParts p) Nat.zero.succ)) :=
  have parts := FieldPolynomial.factors_ne_zero rationalFieldLaws (eqv_powerProduct hp) hp
  (FieldPolynomial.degree_congr fieldTest rationalFieldLaws (eqv_powerProduct hp)).trans
    ((FieldPolynomial.degree_mul fieldTest rationalFieldLaws parts.left parts.right).trans
      ((congrArg (fun s => Nat.add s (degree (powerProduct (separableParts p) Nat.zero.succ)))
        (congrArg Nat.pred ((FieldPolynomial.divides_one_iff fieldTest rationalFieldLaws).mp
          (FieldPolynomial.C_divides_one rationalFieldLaws
            (CoeffList.lead_ne_zero ratiosLaws fieldTest hp))))).trans (Nat.zero_add _)))

/-- **Roots counted with multiplicity.** The multiplicities of the different real roots of a nonzero
polynomial add up to at most the degree. -/
theorem total_multiplicity_le_degree {p : List FiniteRatio}
    (hp : Not (Same ratios p List.nil)) :
    Nat.le (total (multiplicity p) (realRoots p hp)) (degree p) :=
  Eq.subst (motive := Nat.le (total (multiplicity p) (realRoots p hp)))
    (degree_eq_powerProduct hp).symm
    (total_firstChange_le (separableParts p)
      (fun i z => rationalFieldLaws.one_ne_zero (equivalent_trans
        (equivalent_symm ((isSeparableDecomposition hp).lead_eq_one i))
        (CoeffList.lead_congr ratiosLaws fieldTest z)))
      Nat.zero.succ (realRoots p hp) (realRoots_ascending hp)
      (fun _ m => (realRoots_change hp m).right.left.left)).right

end RatioPolynomial

end Omega

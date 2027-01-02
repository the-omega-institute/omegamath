/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.RepeatedRoots
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Splitting
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.WeakInterlacing

/-!
Omega original.

The number of real roots of a rational polynomial below a ratio, counted with multiplicity. It is
always determined. For polynomials with only real roots the numbers for the factors of a product add
up. If the roots of two polynomials alternate strictly, then the two numbers differ by at most one,
also after both polynomials are multiplied by the same factor.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same C linear rootProduct Counts IsMonic withMultiplicity)
open FiniteRatio (Lt Equivalent zero equivalent_symm equivalent_trans)
open RatioInterval.Sequence (RealNumber IsDyadic Precedes Overlap const)
open RatioInterval.Sequence.RealNumber (ofRatio ring ringLaws Equal)

/-! ### Different real numbers and units -/

/-- If one real number precedes another one, then the difference is a unit. -/
theorem unit_of_precedes {x y : RealNumber} (h : Precedes x.val y.val) :
    ring.Divides (ring.sub x y) ring.one :=
  (h.later x.property.nested y.property.nested).elim (fun k hk =>
    have up : Lt ((ring.sub x y).val k).upper zero :=
      FiniteRatio.lt_congr (FiniteRatio.neg_sub _ _) FiniteRatio.neg_zero
        (FiniteRatio.neg_lt_neg (FiniteRatio.sub_pos_iff.mpr (hk k.succ (Nat.le_succ k))))
    have away : RatioInterval.AvoidsZero ((ring.sub x y).val k) :=
      Or.inr ⟨FiniteRatio.lt_of_le_of_lt ((ring.sub x y).property.ordered k) up, up⟩
    ⟨(ring.sub x y).inv k away,
      ringLaws.symm (RatioInterval.Sequence.RealNumber.mul_inv (ring.sub x y) k away)⟩)

/-- The difference of two real roots of a nonzero polynomial is zero or a unit. -/
theorem IsRoot.eqv_or_unit {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    {x y : RealNumber} (hx : IsRoot p x.val) (hy : IsRoot p y.val) :
    Or (Equal x y) (ring.Divides (ring.sub x y) ring.one) :=
  (hx.trichotomy hp hy).elim Or.inl (fun h => Or.inr (h.elim unit_of_precedes (fun h =>
    (unit_of_precedes h).elim (fun c hc => ⟨ring.neg c, ringLaws.trans hc
      (Polynomial.prove ring ringLaws (.cons x (.cons y (.cons c (.nil ring))))
        ((Polynomial.e1.sub Polynomial.e0).mul Polynomial.e2)
        ((Polynomial.e0.sub Polynomial.e1).mul Polynomial.e2.neg) rfl)⟩))))

/-- For a real root of a nonzero polynomial it is decided whether it is smaller than a ratio. -/
theorem IsRoot.below_or_not {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    {x : RealNumber} (hx : IsRoot p x.val) (ρ : FiniteRatio) :
    Or (Below ρ x) (Not (Below ρ x)) :=
  let r := (ofRatio ρ).property
  have nonzero : Not (Same ratios (polynomials.mul p (linear rationalRing ρ)) List.nil) :=
    FieldPolynomial.mul_ne_zero fieldTest rationalFieldLaws hp
      (fun z => rationalFieldLaws.one_ne_zero (z Nat.zero.succ))
  have root : IsRoot (linear rationalRing ρ) (const ρ) := isRoot_point_iff.mpr
    (equivalent_trans (CoeffList.eval_linear rationalRingLaws ρ ρ) (rationalRingLaws.add_neg ρ))
  ((isRoot_mul_iff.mpr (Or.inl hx)).trichotomy nonzero (isRoot_mul_iff.mpr (Or.inr root))).elim
    (fun same => Or.inr (fun h => h.not_overlap same))
    (fun h => h.elim Or.inl (fun h => Or.inr (h.asymm r.ordered r.nested x.property.ordered
      x.property.nested)))

/-! ### The numbers of roots below a ratio -/

/-- The real roots of a nonzero polynomial below a ratio can be counted, each with its
multiplicity. -/
theorem exists_counts_below {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    (ρ : FiniteRatio) : Exists (Counts (Below ρ) (repeatedRoots p hp)) :=
  Counts.exists_of_decided _ (fun _ m => (isRoot_of_mem_repeatedRoots hp m).below_or_not hp ρ)

/-- **Roots of a product.** Let `a` and `b` be nonzero polynomials that split over the real numbers.
Then the number of roots of the product `a b` below a ratio is the sum of the numbers for the two
factors. -/
theorem counts_below_mul {p a b : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    (ha : Not (Same ratios a List.nil)) (hb : Not (Same ratios b List.nil))
    (sa : SplitsOverReals a) (sb : SplitsOverReals b) (e : Same ratios p (polynomials.mul a b))
    (ρ : FiniteRatio) {i j k : Nat} (hi : Counts (Below ρ) (repeatedRoots p hp) i)
    (hj : Counts (Below ρ) (repeatedRoots a ha) j)
    (hk : Counts (Below ρ) (repeatedRoots b hb) k) : Eq i (j.add k) :=
  let P := realPolynomialsLaws
  have tp := (splitsOverReals_iff hp).mp ((sa.mul sb).congr (polynomialsLaws.symm e))
  have ta := (splitsOverReals_iff ha).mp sa
  have tb := (splitsOverReals_iff hb).mp sb
  let A := repeatedRoots a ha
  let B := repeatedRoots b hb
  let L := repeatedRoots p hp
  let lead := fun q : List FiniteRatio =>
    ofRatio (CoeffList.coeff ratios q (degree q))
  have length : Eq (List.append A B).length L.length :=
    List.length_append.trans ((Eq.map₂ Nat.add ((length_repeatedRoots ha).trans ta)
      ((length_repeatedRoots hb).trans tb)).trans
        ((FieldPolynomial.degree_mul fieldTest rationalFieldLaws ha hb).symm.trans
          ((FieldPolynomial.degree_congr fieldTest rationalFieldLaws e).symm.trans
            (tp.symm.trans (length_repeatedRoots hp).symm))))
  have unit : ring.Divides (lead p) ring.one :=
    ⟨ofRatio (CoeffList.coeff ratios p (degree p)).inv, ringLaws.trans
      (RatioInterval.Sequence.RealNumber.ofRatio_isHom.congr (equivalent_symm
        (rationalFieldLaws.mul_inv (CoeffList.coeff_ne_zero_of_size ratiosLaws fieldTest
          (CoeffList.size_eq_succ_pred ratiosLaws fieldTest hp)))))
      (RatioInterval.Sequence.RealNumber.ofRatio_isHom.map_mul _ _)⟩
  have scaled : realPolynomials.eqv
      (realPolynomials.mul (C (lead p)) (rootProduct ring L))
      (realPolynomials.mul (C (ring.mul (lead a) (lead b)))
        (rootProduct ring (List.append A B))) :=
    P.trans (P.symm (eqv_rootProduct_repeatedRoots hp tp)) (P.trans
      (CoeffList.map_congr ringLaws.toCommSemiringLaws
        RatioInterval.Sequence.RealNumber.ofRatio_isHom e)
      (P.trans (CoeffList.map_mul ratiosLaws ringLaws.toCommSemiringLaws
          RatioInterval.Sequence.RealNumber.ofRatio_isHom a b)
        (P.trans (P.mul_congr (eqv_rootProduct_repeatedRoots ha ta)
            (eqv_rootProduct_repeatedRoots hb tb))
          (P.trans (Polynomial.prove realPolynomials P (.cons (C (lead a))
              (.cons (rootProduct ring A) (.cons (C (lead b)) (.cons (rootProduct ring B)
                (.nil realPolynomials)))))
              ((Polynomial.e0.mul Polynomial.e1).mul (Polynomial.e2.mul Polynomial.e3))
              ((Polynomial.e0.mul Polynomial.e2).mul (Polynomial.e1.mul Polynomial.e3)) rfl)
            (P.mul_congr (P.symm ((CoeffList.C_isRingHom ringLaws).map_mul (lead a) (lead b)))
              (P.symm (rootProduct_append A B)))))))
  have same : realPolynomials.eqv (rootProduct ring L) (rootProduct ring (List.append A B)) :=
    CoeffList.IsMonic.eqv_of_scale ringLaws (CoeffList.isMonic_rootProduct ringLaws L)
      (Eq.subst (motive := IsMonic ring _) length
        (CoeffList.isMonic_rootProduct ringLaws (List.append A B))) unit scaled
  have root : ∀ y, List.Mem y (List.append A B) → IsRoot p y.val := fun _ m =>
    IsRoot.of_same (isRoot_mul_iff.mpr ((List.mem_append.mp m).elim
      (fun m => Or.inl (isRoot_of_mem_repeatedRoots ha m))
      (fun m => Or.inr (isRoot_of_mem_repeatedRoots hb m)))) (polynomialsLaws.symm e)
  CoeffList.counts_unique ringLaws (fun _ _ => below_congr ρ)
    (fun z => rationalFieldLaws.one_ne_zero
      (RatioInterval.Sequence.RealNumber.ofRatio_injective z)) L (List.append A B)
    (fun _ y mx my => (isRoot_of_mem_repeatedRoots hp mx).eqv_or_unit hp (root y my))
    same i (j.add k) hi (hj.append hk)

/-! ### Simple roots -/

/-- If a nonzero polynomial has as many different real roots as its degree, then each is simple, and
the list with multiplicities is the list of the different real roots. -/
theorem map_val_repeatedRoots {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    (all : Eq (realRoots p hp).length (degree p)) :
    Eq (List.map Subtype.val (repeatedRoots p hp)) (List.map (realRoot p) (realRoots p hp)) :=
  have simple : ∀ L : List RatioInterval, (∀ I, List.Mem I L → Nat.lt Nat.zero (multiplicity p I)) →
      And (Nat.le L.length (total (multiplicity p) L))
        (Nat.le (total (multiplicity p) L) L.length →
          ∀ I, List.Mem I L → Eq (multiplicity p I) Nat.zero.succ) := fun L =>
    List.rec (motive := fun L => (∀ I, List.Mem I L → Nat.lt Nat.zero (multiplicity p I)) →
        And (Nat.le L.length (total (multiplicity p) L))
          (Nat.le (total (multiplicity p) L) L.length →
            ∀ I, List.Mem I L → Eq (multiplicity p I) Nat.zero.succ))
      (fun _ => ⟨Nat.le_refl _, fun _ _ m => False.elim (List.not_mem_nil m)⟩)
      (fun I L ih h =>
        have rest := ih (fun J m => h J (List.Mem.tail I m))
        have first := h I (List.Mem.head L)
        have one : Eq (Nat.add Nat.zero.succ L.length) L.length.succ :=
          (Nat.succ_add Nat.zero L.length).trans (congrArg Nat.succ (Nat.zero_add L.length))
        ⟨Nat.le_trans (Nat.le_of_eq one.symm) (Nat.add_le_add first rest.left),
          fun l =>
            have l' : Nat.le ((multiplicity p I).add (total (multiplicity p) L))
              (Nat.add Nat.zero.succ L.length) := Nat.le_trans l (Nat.le_of_eq one.symm)
            have a : Eq (multiplicity p I) Nat.zero.succ := Nat.le_antisymm
              (Nat.le_of_add_le_add_right (Nat.le_trans (Nat.add_le_add_left rest.left _) l'))
              first
            have b : Nat.le (total (multiplicity p) L) L.length := Nat.le_of_add_le_add_left
              (Nat.le_trans (Nat.add_le_add_right first _) l')
            fun J m => (List.mem_cons.mp m).elim
              (fun e => (congrArg (multiplicity p) e).trans a) (rest.right b J)⟩) L
  have ones := (simple (realRoots p hp) (fun _ m => (hasMultiplicity_realRoot hp m).isRoot_iff.mp
    (realRoots_root_unique hp m).left.left)).right
      (Nat.le_trans (total_multiplicity_le_degree hp) (Nat.le_of_eq all.symm))
  have build : ∀ (L : List RatioInterval) (h : ∀ I, List.Mem I L → IsDyadic (realRoot p I)),
      (∀ I, List.Mem I L → Eq (multiplicity p I) Nat.zero.succ) →
        Eq (List.map Subtype.val (withMultiplicity (rootPairs p L h)))
          (List.map (realRoot p) L) := fun L =>
    List.rec (motive := fun L => ∀ h : (∀ I, List.Mem I L → IsDyadic (realRoot p I)),
        (∀ I, List.Mem I L → Eq (multiplicity p I) Nat.zero.succ) →
          Eq (List.map Subtype.val (withMultiplicity (rootPairs p L h))) (List.map (realRoot p) L))
      (fun _ _ => rfl)
      (fun I L ih h o =>
        let h' := fun J (m : List.Mem J L) => h J (List.Mem.tail I m)
        let x : RealNumber := ⟨realRoot p I, h I (List.Mem.head L)⟩
        Eq.subst (motive := fun k => Eq (List.map Subtype.val (CoeffList.repeated x k
            (withMultiplicity (rootPairs p L h')))) (List.map (realRoot p) (List.cons I L)))
          (o I (List.Mem.head L)).symm
          (congrArg (List.cons (realRoot p I)) (ih h' (fun J m => o J (List.Mem.tail I m))))) L
  build (realRoots p hp) _ ones

/-- **Alternating roots with a common factor.** Let the nonzero polynomials `p` and `q` have as many
different real roots as their degrees, and let the roots of `p` and `q` alternate strictly,
beginning and ending with roots of `p`. Let `g` split over the real numbers. Then the number of
roots of `p g` below a ratio is the number for `q g` or larger by one. -/
theorem counts_below_of_interlaces {p q g a b : List FiniteRatio}
    (hp : Not (Same ratios p List.nil)) (hq : Not (Same ratios q List.nil))
    (ha : Not (Same ratios a List.nil)) (hb : Not (Same ratios b List.nil))
    (rp : Eq (realRoots p hp).length (degree p)) (rq : Eq (realRoots q hq).length (degree q))
    (h : Interlaces (List.map (realRoot p) (realRoots p hp))
      (List.map (realRoot q) (realRoots q hq))) (sg : SplitsOverReals g)
    (ea : Same ratios a (polynomials.mul p g)) (eb : Same ratios b (polynomials.mul q g))
    (ρ : FiniteRatio) {i j : Nat} (hi : Counts (Below ρ) (repeatedRoots a ha) i)
    (hj : Counts (Below ρ) (repeatedRoots b hb) j) : And (Nat.le j i) (Nat.le i j.succ) :=
  have hg : Not (Same ratios g List.nil) := fun z =>
    have empty : Same ratios polynomials.zero List.nil := CoeffList.C_zero ratiosLaws
    let P := polynomialsLaws
    ha (P.trans ea (P.trans (P.mul_congr (P.refl p) (P.trans z (P.symm empty)))
      (P.trans (P.mul_zero p) empty)))
  let T := fun x : Nat → RatioInterval => Precedes x (const ρ)
  have dyadic : ∀ {f : List FiniteRatio} (hf : Not (Same ratios f List.nil)) x,
      List.Mem x (List.map (realRoot f) (realRoots f hf)) → IsDyadic x := fun hf x m =>
    ((isRootList_realRoots hf).root x m).isDyadic
  (exists_counts_below hp ρ).elim (fun k hk => (exists_counts_below hq ρ).elim (fun l hl =>
    (exists_counts_below hg ρ).elim (fun c hc =>
      have ei := counts_below_mul ha hp hg (splitsOverReals_of_length hp rp) sg ea ρ hi hk hc
      have ej := counts_below_mul hb hq hg (splitsOverReals_of_length hq rq) sg eb ρ hj hl hc
      have hk' : Counts T (List.map (realRoot p) (realRoots p hp)) k :=
        Eq.subst (motive := fun L => Counts T L k) (map_val_repeatedRoots hp rp)
          (Counts.map (S := T) Subtype.val hk)
      have hl' : Counts T (List.map (realRoot q) (realRoots q hq)) l :=
        Eq.subst (motive := fun L => Counts T L l) (map_val_repeatedRoots hq rq)
          (Counts.map (S := T) Subtype.val hl)
      have main := h.counts (T := T) (fun hz hx before less =>
          before.trans hz.nested hx.ordered hx.nested (ofRatio ρ).property.nested less)
        _ _ (dyadic hq) (dyadic hp) k l hk' hl'
      ⟨Nat.le_trans (Nat.le_of_eq ej) (Nat.le_trans (Nat.add_le_add_right main.left c)
          (Nat.le_of_eq ei.symm)),
        Nat.le_trans (Nat.le_of_eq ei) (Nat.le_trans (Nat.add_le_add_right main.right.left c)
          (Nat.le_of_eq ((Nat.succ_add l c).trans (congrArg Nat.succ ej.symm))))⟩)))

end Omega.RatioPolynomial

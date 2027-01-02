/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.RealRoots
public import OmegaMath.Matrix.RationalMat3

/-!
Omega original.

Three ordered rational intervals, strictly one after the other, across each of which a monic cubic
changes sign, are isolating intervals in the sense of `Triple`: the directions rise, fall, rise are
forced. Hence, whenever the computed list of the real roots of a monic cubic has three intervals,
these satisfy the hypotheses of the theorems on three enclosures, and the theorems on a rational
three by three matrix apply without supplied intervals. The list has three intervals exactly when
isolating intervals exist at all.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (Le Lt Equivalent zero)
open CoeffList (Same)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Ordered Inside Mem Rises SignChange mem_lower mem_upper mem_iff_of_ordered)
open RatioInterval.Cubic (monic Triple no_four_signs)

private theorem below {f : FiniteRatio → FiniteRatio} {I : RatioInterval} (h : SignChange f I) :
    Exists (fun x => And (Mem x I) (Le (f x) zero)) :=
  h.elim (fun g => Exists.intro I.lower (And.intro (mem_lower I) g.left))
    (fun g => Exists.intro I.upper (And.intro (mem_upper I) g.right))

private theorem above {f : FiniteRatio → FiniteRatio} {I : RatioInterval} (h : SignChange f I) :
    Exists (fun x => And (Mem x I) (Le zero (f x))) :=
  h.elim (fun g => Exists.intro I.upper (And.intro (mem_upper I) g.right))
    (fun g => Exists.intro I.lower (And.intro (mem_lower I) g.left))

private theorem apart {I J : RatioInterval} (o : Ordered I) (o' : Ordered J)
    (l : Lt I.upper J.lower) {x y : FiniteRatio} (hx : Mem x I) (hy : Mem y J) : Lt x y :=
  FiniteRatio.lt_of_le_of_lt ((mem_iff_of_ordered o).mp hx).right
    (FiniteRatio.lt_of_lt_of_le l ((mem_iff_of_ordered o').mp hy).left)

/-- If the strict case is impossible, a polynomial that falls through zero across an interval is
zero at both of its equivalent ends, so it also rises. -/
private theorem rises_of_falls (q : List FiniteRatio) {I : RatioInterval} (o : Ordered I)
    (h : And (Le zero (value q I.lower)) (Le (value q I.upper) zero))
    (no : Lt I.lower I.upper → False) : Rises (value q) I :=
  (FiniteRatio.equivalent_or_lt_of_le o).elim
    (fun e =>
      have v := value_congr q e
      And.intro (FiniteRatio.le_congr (equivalent_symm v) (equivalent_refl _) h.right)
        (FiniteRatio.le_congr (equivalent_refl _) v h.left))
    (fun l => False.elim (no l))

/-- **Three sign changes of a cubic.** If `x³ - t x² + e x - d` changes sign, in either direction
and with zero allowed at the ends, across three ordered intervals lying strictly one after the
other, then it rises across the first, falls across the second and rises across the third. -/
theorem triple_of_signChange {t e d : FiniteRatio} {I J K : RatioInterval} (oI : Ordered I)
    (oJ : Ordered J) (oK : Ordered K) (l : Lt I.upper J.lower) (g : Lt J.upper K.lower)
    (hI : SignChange (value (monic t e d)) I) (hJ : SignChange (value (monic t e d)) J)
    (hK : SignChange (value (monic t e d)) K) : Triple t e d I J K :=
  have highI := mem_upper I
  have lowJ := mem_lower J
  have highJ := mem_upper J
  have lowK := mem_lower K
  Triple.mk oI oJ oK l g
    (hI.elim (fun h => h) (fun h => rises_of_falls _ oI h (fun s =>
      (above hJ).elim (fun _ hy => (below hK).elim (fun _ hz =>
        no_four_signs s (apart oI oJ l highI hy.left) (apart oJ oK g hy.left hz.left)
          h.left h.right hy.right hz.right)))))
    (have falls : And (Le zero (value (monic t e d) J.lower))
        (Le (value (monic t e d) J.upper) zero) :=
      hJ.elim
        (fun h => (FiniteRatio.equivalent_or_lt_of_le oJ).elim
          (fun s =>
            have v := value_congr (monic t e d) s
            And.intro (FiniteRatio.le_congr (equivalent_refl _) (equivalent_symm v) h.right)
              (FiniteRatio.le_congr v (equivalent_refl _) h.left))
          (fun s => False.elim ((above hI).elim (fun _ hx => (below hK).elim (fun _ hz =>
            no_four_signs (apart oI oJ l hx.left lowJ) s (apart oJ oK g highJ hz.left)
              hx.right h.left h.right hz.right)))))
        (fun h => h)
    And.intro (FiniteRatio.neg_nonpos falls.left) (FiniteRatio.neg_nonneg falls.right))
    (hK.elim (fun h => h) (fun h => rises_of_falls _ oK h (fun s =>
      (above hI).elim (fun _ hx => (below hJ).elim (fun _ hy =>
        no_four_signs (apart oI oJ l hx.left hy.left) (apart oJ oK g hy.left lowK) s
          hx.right hy.right h.left h.right)))))

/-- Three intervals in increasing order, across each of which the cubic changes sign strictly,
satisfy the hypotheses of the theorems on three enclosures. -/
private theorem triple_of_ascending {t e d : FiniteRatio} {I J K : RatioInterval}
    (order : Ascending (List.cons I (List.cons J (List.cons K List.nil))))
    (change : ∀ L, List.Mem L (List.cons I (List.cons J (List.cons K List.nil))) →
      And (Ordered L) (StrictSignChange (value (monic t e d)) L)) : Triple t e d I J K :=
  have i := change I (List.Mem.head _)
  have j := change J (List.Mem.tail _ (List.Mem.head _))
  have k := change K (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have first := List.pairwise_cons.mp order
  have second := List.pairwise_cons.mp first.right
  triple_of_signChange i.left j.left k.left (first.left J (List.Mem.head _))
    (second.left K (List.Mem.head _)) i.right.signChange j.right.signChange k.right.signChange

/-- **Separable cubics without supplied intervals.** If `q = x³ - t x² + e x - d` is given with
`u q + v q' = 1` and its computed list has the three members `I`, `J` and `K`, then these satisfy
the hypotheses of the theorems on three enclosures. -/
theorem triple_of_isolate {t e d : FiniteRatio} {I J K : RatioInterval}
    (s : Separation (monic t e d)) (h : Eq (isolate (monic t e d) s)
      (List.cons I (List.cons J (List.cons K List.nil)))) : Triple t e d I J K :=
  triple_of_ascending (Eq.subst (motive := Ascending) h (isolate_ascending (monic t e d) s))
    (fun L m =>
      have c := (isolate_change s (Eq.subst (motive := fun X => List.Mem L X) h.symm m)).right
      And.intro c.left.left c.right)

/-! ### Every monic cubic -/

/-- A cubic with highest coefficient one is not zero. -/
theorem monic_ne_zero (t e d : FiniteRatio) : Not (Same ratios (monic t e d) List.nil) := fun z =>
  FiniteRatio.ne_zero_of_pos FiniteRatio.zero_lt_one (z Nat.zero.succ.succ.succ)

/-- If a divisor of a nonzero polynomial has at least as many coefficients, then the two change sign
strictly across the same intervals, because the quotient is a nonzero constant. -/
private theorem change_of_size {p q : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    (hq : polynomials.Divides q p) (le : Nat.le (size p) (size q)) {I : RatioInterval}
    (h : StrictSignChange (value q) I) : StrictSignChange (value p) I :=
  hq.elim (fun s hs =>
    have factors := FieldPolynomial.factors_ne_zero rationalFieldLaws hs hp
    have one : Nat.le (size s) Nat.zero.succ :=
      have l := CoeffList.size_eq_succ_pred ratiosLaws fieldTest factors.left
      have r := CoeffList.size_eq_succ_pred ratiosLaws fieldTest factors.right
      have whole := CoeffList.size_mul ratiosLaws fieldTest
        (rationalFieldLaws.noZeroDivisors fieldTest) l r
      have total : Nat.le (((size q).pred.add (size s).pred).succ) ((size q).pred.succ) :=
        Eq.subst (motive := fun n => Nat.le n ((size q).pred.succ))
          ((CoeffList.size_congr ratiosLaws fieldTest hs).trans whole)
          (Eq.subst (motive := fun n => Nat.le (size p) n) l le)
      Eq.subst (motive := fun n => Nat.le n Nat.zero.succ) r.symm
        (Nat.succ_le_succ (Nat.le_of_add_le_add_left (Nat.le_of_succ_le_succ total)))
    let c := CoeffList.coeff ratios s Nat.zero
    have constant : Same ratios s (CoeffList.C c) := fun k =>
      Nat.casesOn (motive := fun k => Equivalent (CoeffList.coeff ratios s k)
          (CoeffList.coeff ratios (CoeffList.C c) k)) k (equivalent_refl c)
        (fun k => CoeffList.coeff_eq_zero_of_size_le ratiosLaws fieldTest
          (Nat.le_trans one (Nat.succ_le_succ (Nat.zero_le k))))
    have nonzero : Not (Equivalent c zero) := fun z => factors.right
      (polynomialsLaws.trans constant (fun k => Nat.casesOn (motive := fun k => Equivalent
        (CoeffList.coeff ratios (CoeffList.C c) k) zero) k z (fun _ => equivalent_refl zero)))
    have values : ∀ y, Equivalent (value p y) ((value q y).mul c) := fun y =>
      equivalent_trans (value_same hs y) (equivalent_trans (value_mul q s y)
        (FiniteRatio.mul_congr (equivalent_refl _) (equivalent_trans (value_same constant y)
          (CoeffList.aeval_C ratiosLaws c y))))
    (FiniteRatio.lt_or_le zero c).elim
      (fun pos =>
        have up : ∀ {y}, Lt zero (value q y) → Lt zero (value p y) := fun {y} l =>
          FiniteRatio.lt_congr (equivalent_refl _) (equivalent_symm (values y))
            (FiniteRatio.mul_pos l pos)
        have down : ∀ {y}, Lt (value q y) zero → Lt (value p y) zero := fun {y} l =>
          FiniteRatio.neg_of_neg_pos (FiniteRatio.lt_congr (equivalent_refl _)
            (equivalent_trans (FiniteRatio.neg_mul _ _)
              (FiniteRatio.neg_congr (equivalent_symm (values y))))
            (FiniteRatio.mul_pos (FiniteRatio.neg_pos_of_neg l) pos))
        h.elim (fun g => Or.inl (And.intro (down g.left) (up g.right)))
          (fun g => Or.inr (And.intro (up g.left) (down g.right))))
      (fun nonpos =>
        have pos : Lt zero c.neg := FiniteRatio.neg_pos_of_neg (And.intro nonpos nonzero)
        have mul_neg : ∀ x : FiniteRatio, Equivalent (x.mul c.neg) (x.mul c).neg := fun x =>
          equivalent_trans (FiniteRatio.mul_comm x c.neg) (equivalent_trans
            (FiniteRatio.neg_mul c x) (FiniteRatio.neg_congr (FiniteRatio.mul_comm c x)))
        have up : ∀ {y}, Lt (value q y) zero → Lt zero (value p y) := fun {y} l =>
          FiniteRatio.lt_congr (equivalent_refl _)
            (equivalent_trans (FiniteRatio.neg_mul _ _) (equivalent_trans
              (FiniteRatio.neg_congr (mul_neg _)) (equivalent_trans (FiniteRatio.neg_neg _)
                (equivalent_symm (values y)))))
            (FiniteRatio.mul_pos (FiniteRatio.neg_pos_of_neg l) pos)
        have down : ∀ {y}, Lt zero (value q y) → Lt (value p y) zero := fun {y} l =>
          FiniteRatio.neg_of_neg_pos (FiniteRatio.lt_congr (equivalent_refl _)
            (equivalent_trans (mul_neg _) (FiniteRatio.neg_congr (equivalent_symm (values y))))
            (FiniteRatio.mul_pos l pos))
        h.elim (fun g => Or.inr (And.intro (up g.left) (down g.right)))
          (fun g => Or.inl (And.intro (down g.left) (up g.right)))))

/-- **Cubics without supplied intervals.** If the computed list of the real roots of
`x³ - t x² + e x - d` has the three members `I`, `J` and `K`, then these satisfy the hypotheses of
the theorems on three enclosures. -/
theorem triple_of_realRoots {t e d : FiniteRatio} {I J K : RatioInterval}
    (h : Eq (realRoots (monic t e d) (monic_ne_zero t e d))
      (List.cons I (List.cons J (List.cons K List.nil)))) : Triple t e d I J K :=
  have hp := monic_ne_zero t e d
  have large : Nat.le (size (monic t e d)) (size (separablePart (monic t e d))) :=
    Nat.le_trans (CoeffList.size_le_length ratiosLaws fieldTest (monic t e d))
      (Eq.subst (motive := fun L : List RatioInterval =>
        Nat.lt L.length (size (separablePart (monic t e d)))) h (length_realRoots_lt_size hp).left)
  triple_of_ascending (Eq.subst (motive := Ascending) h (realRoots_ascending hp)) (fun L m =>
    have c := (realRoots_change hp (Eq.subst (motive := fun X => List.Mem L X) h.symm m)).right
    And.intro c.left.left (change_of_size hp (separablePart_divides _) large c.right))

/-- A list of length three has three members. -/
private theorem three_members {A : Type u} (L : List A)
    (h : Eq L.length Nat.zero.succ.succ.succ) :
    Exists (fun a => Exists (fun b => Exists (fun c =>
      Eq L (List.cons a (List.cons b (List.cons c List.nil)))))) :=
  List.casesOn (motive := fun L => Eq L.length Nat.zero.succ.succ.succ → Exists (fun a =>
      Exists (fun b => Exists (fun c => Eq L (List.cons a (List.cons b (List.cons c List.nil)))))))
    L (fun h => Nat.noConfusion h)
    (fun a L => List.casesOn (motive := fun L => Eq (List.cons a L).length Nat.zero.succ.succ.succ →
        Exists (fun a' => Exists (fun b => Exists (fun c =>
          Eq (List.cons a L) (List.cons a' (List.cons b (List.cons c List.nil)))))))
      L (fun h => Nat.noConfusion (Nat.succ.inj h))
      (fun b L => List.casesOn (motive := fun L =>
          Eq (List.cons a (List.cons b L)).length Nat.zero.succ.succ.succ →
          Exists (fun a' => Exists (fun b' => Exists (fun c => Eq (List.cons a (List.cons b L))
            (List.cons a' (List.cons b' (List.cons c List.nil)))))))
        L (fun h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h)))
        (fun c L => List.casesOn (motive := fun L =>
            Eq (List.cons a (List.cons b (List.cons c L))).length Nat.zero.succ.succ.succ →
            Exists (fun a' => Exists (fun b' => Exists (fun c' =>
              Eq (List.cons a (List.cons b (List.cons c L)))
                (List.cons a' (List.cons b' (List.cons c' List.nil)))))))
          L (fun _ => Exists.intro a (Exists.intro b (Exists.intro c rfl)))
          (fun _ _ h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))))) h

/-- A change of sign across an ordered interval, with zero allowed at the ends, gives a real root in
the interval by bisection. -/
theorem exists_isRoot_of_signChange {p : List FiniteRatio} {I : RatioInterval} (o : Ordered I)
    (h : SignChange (value p) I) : Exists (fun r => And (IsRoot p r) (∀ k, Inside (r k) I)) :=
  have bisected : ∀ f : FiniteRatio → FiniteRatio,
      (∀ k, SignChange (value p) (RatioInterval.Sequence.bisect f I k)) →
      Exists (fun r => And (IsRoot p r) (∀ k, Inside (r k) I)) := fun f g =>
    Exists.intro (RatioInterval.Sequence.sample (RatioInterval.Sequence.shift
        (FiniteRatio.ceilLog2 I.width)) (RatioInterval.Sequence.bisect f I))
      (And.intro (IsRoot.mk
          (RatioInterval.Sequence.isDyadic_bisect f o (FiniteRatio.le_twoPow_ceilLog2 _))
          (RatioInterval.Sequence.overlap_evaluate_zero (fun _ => g _)))
        (fun _ => RatioInterval.Sequence.bisect_inside f o _))
  h.elim
    (fun g => bisected (value p) (fun k => Or.inl (RatioInterval.Sequence.rises_bisect g k)))
    (fun g => bisected (fun y => (value p y).neg) (fun k => RatioInterval.signChange_of_neg
      (RatioInterval.Sequence.rises_bisect (f := fun y => (value p y).neg)
        (And.intro (FiniteRatio.neg_nonpos g.left) (FiniteRatio.neg_nonneg g.right)) k)))

/-- **Completeness for cubics.** The computed list of the real roots of `x³ - t x² + e x - d` has
length three exactly when isolating intervals as in `Triple` exist at all. -/
theorem length_realRoots_eq_three_iff {t e d : FiniteRatio} :
    Iff (Eq (realRoots (monic t e d) (monic_ne_zero t e d)).length Nat.zero.succ.succ.succ)
      (Exists (fun I => Exists (fun J => Exists (Triple t e d I J)))) :=
  have hp := monic_ne_zero t e d
  Iff.intro
    (fun h => (three_members _ h).elim (fun I h => h.elim (fun J h => h.elim (fun K h =>
      Exists.intro I (Exists.intro J (Exists.intro K (triple_of_realRoots h)))))))
    (fun h => h.elim (fun _ h => h.elim (fun _ h => h.elim (fun _ h =>
      (exists_isRoot_of_signChange h.orderedFirst (Or.inl h.risesFirst)).elim (fun x hx =>
        (exists_isRoot_of_signChange h.orderedSecond
            (RatioInterval.signChange_of_neg h.fallsSecond)).elim (fun y hy =>
          (exists_isRoot_of_signChange h.orderedThird (Or.inl h.risesThird)).elim (fun z hz =>
            have distinct : ∀ {S T : RatioInterval} {a b : Nat → RatioInterval},
                (∀ k, Inside (a k) S) → (∀ k, Inside (b k) T) → Lt S.upper T.lower →
                Not (RatioInterval.Sequence.Overlap a b) := fun ia ib l o =>
              FiniteRatio.lt_iff_not_le.mp l (FiniteRatio.le_trans (ib Nat.zero).left
                (FiniteRatio.le_trans (o Nat.zero).right (ia Nat.zero).right))
            have first := distinct hx.right hy.right h.apartFirst
            have second := distinct hy.right hz.right h.apartSecond
            have outer := distinct hx.right hz.right (FiniteRatio.lt_of_lt_of_le h.apartFirst
              (FiniteRatio.le_trans h.orderedSecond h.apartSecond.left))
            have members : ∀ r, List.Mem r (List.cons x (List.cons y (List.cons z List.nil))) →
                IsRoot (monic t e d) r := List.forall_mem_cons.mpr (And.intro hx.left
              (List.forall_mem_cons.mpr (And.intro hy.left (List.forall_mem_cons.mpr
                (And.intro hz.left (fun _ m => False.elim (List.not_mem_nil m)))))))
            Nat.le_antisymm
              (Nat.le_of_succ_le_succ (Nat.le_trans (length_realRoots_lt_size hp).right
                (CoeffList.size_le_length ratiosLaws fieldTest (monic t e d))))
              (length_le_realRoots hp members (List.pairwise_cons.mpr (And.intro
                (List.forall_mem_cons.mpr (And.intro first (List.forall_mem_cons.mpr
                  (And.intro outer (fun _ m => False.elim (List.not_mem_nil m))))))
                (List.pairwise_cons.mpr (And.intro
                  (List.forall_mem_cons.mpr (And.intro second
                    (fun _ m => False.elim (List.not_mem_nil m))))
                  (List.pairwise_cons.mpr (And.intro
                    (fun _ m => False.elim (List.not_mem_nil m)) List.Pairwise.nil))))))))))))))

end Omega.RatioPolynomial

namespace Omega.RationalMat3

open RatioPolynomial (realRoots monic_ne_zero)

/-- If the computed list of the real roots of the characteristic polynomial of a rational three by
three matrix has the three members `I`, `J` and `K`, then these isolate the eigenvalues, so the
theorems on the trace, the minors, the determinant and the rational eigenvalues apply without
supplied intervals. -/
theorem isolates_of_realRoots {A : RationalMat3} {I J K : RatioInterval}
    (h : Eq (realRoots A.characteristic (monic_ne_zero A.trace A.minors A.det))
      (List.cons I (List.cons J (List.cons K List.nil)))) : A.Isolates I J K :=
  RatioPolynomial.triple_of_realRoots h

/-- The characteristic polynomial of the matrix with rows `(2, 1, 0)`, `(1, 2, 1)` and `(0, 1, 2)`
has a list of three intervals. -/
theorem length_realRoots_path : Eq (realRoots path.characteristic
    (monic_ne_zero path.trace path.minors path.det)).length Nat.zero.succ.succ.succ :=
  RatioPolynomial.length_realRoots_eq_three_iff.mpr
    (Exists.intro _ (Exists.intro _ (Exists.intro _ path_isolates)))

end Omega.RationalMat3

/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.SignChange

/-!
Omega original.

The step from a polynomial `p` of a chain to the next one `r = (X - c) p - d q`. When `p` has `k`
real roots in increasing order, at which `q` has alternating signs, then `r` has the opposite signs
at these roots. So `r` changes its sign between two neighbouring roots of `p`, before the first one
and after the last one. This gives `k + 1` real roots of `r`, separated by the roots of `p`.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same C linear IsMonic)
open FiniteRatio (Le Lt Equivalent zero one equivalent_refl equivalent_symm equivalent_trans
  lt_iff_not_le)
open Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5)
open RatioInterval (Mem Inside mem_lower mem_upper)
open RatioInterval.Sequence (Precedes precedes_of_levels)

/-- The sign `(-1) ^ j`. -/
def alternating (j : Nat) : FiniteRatio :=
  Nat.rec (motive := fun _ => FiniteRatio) one (fun _ s => s.neg) j

/-- The sign `(-1) ^ j` is `1` or `-1`. -/
theorem alternating_cases (j : Nat) :
    Or (Eq (alternating j) one) (Eq (alternating j) one.neg) :=
  Nat.rec (motive := fun j => Or (Eq (alternating j) one) (Eq (alternating j) one.neg))
    (Or.inl rfl)
    (fun _ ih => ih.elim (fun e => Or.inr (congrArg FiniteRatio.neg e))
      (fun e => Or.inl (congrArg FiniteRatio.neg e))) j

/-! ### Finitely many choices -/

/-- If each of the first `n` conditions holds from some level on, then there is a common level from
which on all of them hold. -/
theorem exists_common_level {P : Nat → Nat → Prop} (n : Nat)
    (h : ∀ i, Nat.lt i n → Exists (fun N => ∀ k, Nat.le N k → P i k)) :
    Exists (fun N => ∀ i, Nat.lt i n → ∀ k, Nat.le N k → P i k) :=
  Nat.rec (motive := fun n =>
      (∀ i, Nat.lt i n → Exists (fun N => ∀ k, Nat.le N k → P i k)) →
        Exists (fun N => ∀ i, Nat.lt i n → ∀ k, Nat.le N k → P i k))
    (fun _ => Exists.intro Nat.zero (fun i l => False.elim (Nat.not_succ_le_zero i l)))
    (fun n ih h => (ih (fun i l => h i (Nat.le.step l))).elim (fun M hM =>
      (h n (Nat.le_refl _)).elim (fun N hN => Exists.intro (Nat.max M N) (fun i l k hk =>
        (Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ l)).elim
          (fun e => Eq.subst (motive := fun i => P i k) e.symm
            (hN k (Nat.le_trans (Nat.le_max_right M N) hk)))
          (fun l => hM i l k (Nat.le_trans (Nat.le_max_left M N) hk)))))) n h

/-- Finitely many objects, one for each index below `n`, can be collected in one function. -/
theorem exists_function {B : Type} (d : B) (n : Nat) : ∀ {P : Nat → B → Prop},
    (∀ i, Nat.lt i n → Exists (P i)) → Exists (fun f : Nat → B => ∀ i, Nat.lt i n → P i (f i)) :=
  Nat.rec (motive := fun n => ∀ {P : Nat → B → Prop}, (∀ i, Nat.lt i n → Exists (P i)) →
      Exists (fun f : Nat → B => ∀ i, Nat.lt i n → P i (f i)))
    (fun _ => Exists.intro (fun _ => d) (fun i l => False.elim (Nat.not_succ_le_zero i l)))
    (fun _ ih {P} h => (h Nat.zero (Nat.succ_pos _)).elim (fun b hb =>
      (ih (P := fun i => P i.succ) (fun i l => h i.succ (Nat.succ_le_succ l))).elim (fun f hf =>
        Exists.intro (fun i => Nat.casesOn (motive := fun _ => B) i b f) (fun i =>
          Nat.casesOn (motive := fun i => Nat.lt i _ →
              P i (Nat.casesOn (motive := fun _ => B) i b f))
            i (fun _ => hb) (fun i l => hf i (Nat.le_of_succ_le_succ l)))))) n

/-! ### Signs far away -/

/-- From some rational point on to the right, `p` is positive and at least as large as `|q|`. -/
def DominatesRight (q p : List FiniteRatio) : Prop := Exists (fun M => ∀ t, Le M t →
  And (Lt zero (value p t)) (Le (value q t).abs (value p t)))

/-- From some rational point on to the left, `e p` is positive and at least as large as `|q|`. -/
def DominatesLeft (e : FiniteRatio) (q p : List FiniteRatio) : Prop := Exists (fun M => ∀ t,
  Le t M → And (Lt zero (e.mul (value p t))) (Le (value q t).abs (e.mul (value p t))))

/-- If `s ≥ |d| + 1`, `|Q| ≤ P` and `|y| ≤ |d| |Q|`, then `P ≤ s P - y`. -/
private theorem dominate {s d P Q y : FiniteRatio} (hP : Lt zero P) (hQ : Le Q.abs P)
    (hs : Le (d.abs.add one) s) (hy : Le y.abs (d.abs.mul Q.abs)) :
    Le P ((s.mul P).sub y) :=
  let l := rationalRingLaws
  have y' : Le y (d.abs.mul P) := FiniteRatio.le_trans (FiniteRatio.le_abs_self y)
    (FiniteRatio.le_trans hy (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.abs_nonneg d) hQ))
  have big : Le ((d.abs.add one).mul P) (s.mul P) :=
    FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.le_of_lt hP) hs
  FiniteRatio.le_congr
    (prove rationalRing l (.cons d.abs (.cons P (.nil rationalRing)))
      (((e0.add .one).mul e1).add (e0.mul e1).neg) e1 rfl) (equivalent_refl _)
    (FiniteRatio.add_le_add big (FiniteRatio.neg_le_neg y'))

/-- The next polynomial is positive far to the right and dominates the previous one there. -/
theorem DominatesRight.recurrence {q p : List FiniteRatio} (h : DominatesRight q p)
    (c d : FiniteRatio) : DominatesRight p (recurrence c d q p) :=
  h.elim (fun M hM => Exists.intro (FiniteRatio.max M (c.add (d.abs.add one))) (fun t ht =>
    have g := hM t (FiniteRatio.le_trans (FiniteRatio.le_max_left _ _) ht)
    have far : Le (d.abs.add one) (t.sub c) := FiniteRatio.le_sub_iff_add_le.mpr
      (FiniteRatio.le_trans (FiniteRatio.le_max_right _ _) ht)
    have large : Le (value p t) (value (RatioPolynomial.recurrence c d q p) t) :=
      FiniteRatio.le_congr (equivalent_refl _) (equivalent_symm (value_recurrence c d q p t))
        (dominate g.left g.right far (FiniteRatio.le_of_equivalent (FiniteRatio.abs_mul d _)))
    And.intro (FiniteRatio.lt_of_lt_of_le g.left large) (FiniteRatio.le_congr
      (equivalent_symm (FiniteRatio.abs_of_nonneg (FiniteRatio.le_of_lt g.left)))
      (equivalent_refl _) large)))

/-- Far to the left the next polynomial has the opposite sign and dominates the previous one. -/
theorem DominatesLeft.recurrence {e : FiniteRatio} (he : Or (Eq e one) (Eq e one.neg))
    {q p : List FiniteRatio} (h : DominatesLeft e q p) (c d : FiniteRatio) :
    DominatesLeft e.neg p (recurrence c d q p) :=
  let l := rationalRingLaws
  have unit : Equivalent e.abs one := he.elim
    (fun h => Eq.subst (motive := fun e => Equivalent e.abs one) h.symm
      (FiniteRatio.abs_of_nonneg FiniteRatio.zero_le_one))
    (fun h => Eq.subst (motive := fun e => Equivalent e.abs one) h.symm
      (equivalent_trans (FiniteRatio.abs_neg one)
        (FiniteRatio.abs_of_nonneg FiniteRatio.zero_le_one)))
  have same : ∀ v : FiniteRatio, Equivalent (e.mul v).abs v.abs := fun v =>
    l.trans (FiniteRatio.abs_mul e v) (l.trans (l.mul_congr unit (l.refl _)) (l.one_mul _))
  h.elim (fun M hM => Exists.intro (FiniteRatio.min M (c.sub (d.abs.add one))) (fun t ht =>
    have g := hM t (FiniteRatio.le_trans ht (FiniteRatio.min_le_left _ _))
    have far : Le (d.abs.add one) (c.sub t) := FiniteRatio.le_sub_iff_add_le.mpr
      (FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.sub_add_cancel c (d.abs.add one))
        (FiniteRatio.add_le_add_right (FiniteRatio.le_trans ht (FiniteRatio.min_le_right _ _))
          (d.abs.add one)))
    have small : Le ((d.mul (e.mul (value q t))).neg).abs (d.abs.mul (value q t).abs) :=
      FiniteRatio.le_of_equivalent (l.trans (FiniteRatio.abs_neg _)
        (l.trans (FiniteRatio.abs_mul d _) (l.mul_congr (l.refl _) (same _))))
    have large : Le (e.mul (value p t))
        (e.neg.mul (value (RatioPolynomial.recurrence c d q p) t)) :=
      FiniteRatio.le_congr (equivalent_refl _)
        (l.trans (prove rationalRing l (.cons c (.cons t (.cons e (.cons (value p t)
              (.cons d (.cons (value q t) (.nil rationalRing)))))))
            (((e0.sub e1).mul (e2.mul e3)).sub (e4.mul (e2.mul e5)).neg)
            (e2.neg.mul (((e1.sub e0).mul e3).sub (e4.mul e5))) rfl)
          (l.mul_congr (l.refl _) (l.symm (value_recurrence c d q p t))))
        (dominate g.left g.right far small)
    And.intro (FiniteRatio.lt_of_lt_of_le g.left large) (FiniteRatio.le_congr
      (l.trans (l.symm (FiniteRatio.abs_of_nonneg (FiniteRatio.le_of_lt g.left))) (same _))
      (equivalent_refl _) large)))

/-! ### The sign at a root of the previous member -/

/-- A number multiplied by `1` or `-1` is at most its absolute value. -/
private theorem sign_mul_le_abs {e : FiniteRatio} (he : Or (Eq e one) (Eq e one.neg))
    (v : FiniteRatio) : Le (e.mul v) v.abs :=
  let l := rationalRingLaws
  he.elim
    (fun h => Eq.subst (motive := fun e => Le (e.mul v) v.abs) h.symm
      (FiniteRatio.le_congr (x := v) (l.symm (l.one_mul v)) (equivalent_refl _)
        (FiniteRatio.le_abs_self v)))
    (fun h => Eq.subst (motive := fun e => Le (e.mul v) v.abs) h.symm
      (FiniteRatio.le_congr (l.trans (l.neg_congr (l.symm (l.one_mul v)))
        (l.symm (l.neg_mul one v))) (equivalent_refl _) (FiniteRatio.neg_le_abs v)))

/-- At a root of `p` where `q` has the sign `e`, the polynomial `(X - c) p - d q` with a positive
`d` has the opposite sign. -/
theorem IsRoot.recurrence_sign {q p : List FiniteRatio} {x : Nat → RatioInterval}
    (hx : IsRoot p x) {e : FiniteRatio} (he : Or (Eq e one) (Eq e one.neg)) (c : FiniteRatio)
    {d : FiniteRatio} (hd : Lt FiniteRatio.zero d)
    (h : StaysAbove (fun t => e.mul (value q t)) x) :
    Exists (fun N => ∀ k, Nat.le N k → ∀ t, Mem t (x k) →
      Lt (e.mul (value (recurrence c d q p) t)) FiniteRatio.zero) :=
  let l := rationalRingLaws
  let f := polynomials.mul (linear rationalRing c) p
  have hf : IsRoot f x := hx.of_divides (CommRingOps.Divides.mul_left polynomialsLaws _ p)
  h.elim (fun δ hδ => hδ.right.elim (fun M hM =>
    have pos : Lt FiniteRatio.zero (d.mul δ) := FiniteRatio.mul_pos hd hδ.left
    (hf.vanishes (d.mul δ).half (FiniteRatio.half_pos pos)).elim (fun N hN =>
      Exists.intro (Nat.max M N) (fun k hk t ht => lt_iff_not_le.mpr (fun no =>
        have read : Equivalent (e.mul (value (recurrence c d q p) t))
            ((e.mul (value f t)).sub (d.mul (e.mul (value q t)))) :=
          l.trans (l.mul_congr (l.refl e) (l.trans (value_add _ _ t) (l.add_congr (l.refl _)
              (l.trans (value_neg _ t) (l.neg_congr (l.trans (value_mul (C d) q t)
                (l.mul_congr (CoeffList.aeval_C ratiosLaws d t) (l.refl _))))))))
            (prove rationalRing l (.cons e (.cons (value f t) (.cons d (.cons (value q t)
                (.nil rationalRing))))) (e0.mul (e1.sub (e2.mul e3)))
              ((e0.mul e1).sub (e2.mul (e0.mul e3))) rfl)
        have above : Le (d.mul (e.mul (value q t))) (e.mul (value f t)) :=
          FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (equivalent_refl _) read no)
        have below : Le (d.mul δ) (d.mul (e.mul (value q t))) :=
          FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_of_lt hd)
            (hM k (Nat.le_trans (Nat.le_max_left M N) hk) t ht)
        lt_iff_not_le.mp (half_lt pos) (FiniteRatio.le_trans below (FiniteRatio.le_trans above
          (FiniteRatio.le_trans (sign_mul_le_abs he _)
            (hN k (Nat.le_trans (Nat.le_max_right M N) hk) t ht)))))))))

/-! ### One step of the chain -/

/-- The real numbers `x 0, ..., x (k - 1)` are roots of `p` in strictly increasing order, `q` is
positive at the last one and has alternating signs at them, and far away on both sides `p` has the
signs of a monic polynomial of degree `k` and is at least as large as `q`. -/
structure SeparatedRoots (q p : List FiniteRatio) (k : Nat) (x : Nat → Nat → RatioInterval) :
    Prop where
  root : ∀ i, Nat.lt i k → IsRoot p (x i)
  order : ∀ i, Nat.lt i.succ k → Precedes (x i) (x i.succ)
  sign : ∀ i j, Eq (i.succ.add j) k →
    StaysAbove (fun t => (alternating j).mul (value q t)) (x i)
  right : DominatesRight q p
  left : DominatesLeft (alternating k) q p

private theorem ne_zero_of_sign {e v : FiniteRatio} (h : Or (Lt zero (e.mul v))
    (Lt (e.mul v) zero)) : Not (Equivalent v zero) := fun z =>
  have product : Equivalent (e.mul v) zero := rationalRingLaws.trans
    (rationalRingLaws.mul_congr (equivalent_refl e) z) (rationalRingLaws.mul_zero e)
  h.elim (fun h => FiniteRatio.ne_zero_of_pos h product) (fun h => h.right product)

private theorem neg_sign {e v : FiniteRatio} (h : Lt zero (e.neg.mul v)) :
    Lt (e.mul v) zero :=
  FiniteRatio.neg_of_neg_pos (FiniteRatio.lt_congr (equivalent_refl _)
    (rationalRingLaws.neg_mul e v) h)

private theorem sign_neg {e v : FiniteRatio} (h : Lt (e.mul v) zero) :
    Lt zero (e.neg.mul v) :=
  FiniteRatio.lt_congr (equivalent_refl _) (equivalent_symm (rationalRingLaws.neg_mul e v))
    (FiniteRatio.neg_pos_of_neg h)

/-- **One step of the chain.** If `p` has `k` separated real roots and `d` is positive, then
`r = (X - c) p - d q` has `k + 1` separated real roots, and the roots of `p` lie strictly between
them: `z 0 < x 0 < z 1 < x 1 < ... < x (k - 1) < z k`. -/
theorem SeparatedRoots.step {q p : List FiniteRatio} {k : Nat} {x : Nat → Nat → RatioInterval}
    (h : SeparatedRoots q p k x) (c : FiniteRatio) {d : FiniteRatio}
    (hd : Nat.lt Nat.zero k → Lt zero d)
    (hr : Not (Same ratios (recurrence c d q p) List.nil))
    (w : BoundedBelow (value (wronskian p (recurrence c d q p)))) :
    Exists (fun z => And (SeparatedRoots p (recurrence c d q p) k.succ z)
      (∀ i, Nat.lt i k → And (Precedes (z i) (x i)) (Precedes (x i) (z i.succ)))) :=
  let r := recurrence c d q p
  have levels : Exists (fun N => ∀ i, Nat.lt i k → ∀ m, Nat.le N m →
      And (∀ j, Eq (i.succ.add j) k → ∀ t, Mem t (x i m) →
          Lt ((alternating j).mul (value r t)) zero)
        (Nat.lt i.succ k → Lt (x i m).upper (x i.succ m).lower)) :=
    exists_common_level k (fun i hi =>
      let j := k.sub i.succ
      have ej : Eq (i.succ.add j) k := Nat.add_sub_of_le hi
      ((h.root i hi).recurrence_sign (alternating_cases j) c
          (hd (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)) (h.sign i j ej)).elim (fun M hM =>
        have same : ∀ j', Eq (i.succ.add j') k → Eq j j' := fun _ e =>
          Nat.add_left_cancel (ej.trans e.symm)
        have signs : ∀ m, Nat.le M m → ∀ j', Eq (i.succ.add j') k → ∀ t, Mem t (x i m) →
            Lt ((alternating j').mul (value r t)) zero := fun m hm _ e =>
          Eq.subst (motive := fun j' => ∀ t, Mem t (x i m) →
            Lt ((alternating j').mul (value r t)) zero) (same _ e) (hM m hm)
        (Nat.lt_or_ge i.succ k).elim
          (fun l => ((h.order i l).later (h.root i hi).isDyadic.nested
              (h.root i.succ l).isDyadic.nested).elim (fun N hN =>
            Exists.intro (Nat.max M N) (fun m hm => And.intro
              (signs m (Nat.le_trans (Nat.le_max_left M N) hm))
              (fun _ => hN m (Nat.le_trans (Nat.le_max_right M N) hm)))))
          (fun g => Exists.intro M (fun m hm => And.intro (signs m hm)
            (fun l => False.elim (Nat.lt_irrefl k (Nat.lt_of_le_of_lt g l)))))))
  levels.elim (fun N hN =>
    (h.left.recurrence (alternating_cases k) c d).elim (fun A hA =>
      (h.right.recurrence c d).elim (fun B hB =>
        have start : ∀ i, Nat.lt i k.succ → Exists (fun a => And
            (∀ j, Eq (i.add j) k → Lt ((alternating j).mul (value r a)) zero)
            (And (∀ i', Eq i i'.succ → Le (x i' N).upper a)
              (Nat.lt i k → Le a (x i N).lower))) := fun i =>
          Nat.casesOn (motive := fun i => Nat.lt i k.succ → Exists (fun a => And
              (∀ j, Eq (i.add j) k → Lt ((alternating j).mul (value r a)) zero)
              (And (∀ i', Eq i i'.succ → Le (x i' N).upper a)
                (Nat.lt i k → Le a (x i N).lower)))) i
            (fun _ => Exists.intro (FiniteRatio.min A (x Nat.zero N).lower) (And.intro
              (fun j e => Eq.subst (motive := fun j => Lt ((alternating j).mul
                  (value r (FiniteRatio.min A (x Nat.zero N).lower))) zero)
                (e.symm.trans (Nat.zero_add j))
                (neg_sign (hA _ (FiniteRatio.min_le_left _ _)).left))
              (And.intro (fun _ e => Nat.noConfusion e)
                (fun _ => FiniteRatio.min_le_right _ _))))
            (fun i hi =>
              have below := hN i (Nat.lt_of_succ_lt_succ hi) N (Nat.le_refl N)
              Exists.intro (x i N).upper (And.intro
                (fun j e => below.left j e _ (mem_upper _))
                (And.intro (fun _ e => Eq.subst (motive := fun t => Le (x t N).upper (x i N).upper)
                    (Nat.succ.inj e) (FiniteRatio.le_refl _))
                  (fun l => FiniteRatio.le_of_lt (below.right l)))))
        have finish : ∀ i, Nat.lt i k.succ → ∀ a, (Nat.lt i k → Le a (x i N).lower) →
            Exists (fun b => And (Le a b) (And
              (∀ j, Eq (i.add j) k → Lt zero ((alternating j).mul (value r b)))
              (Nat.lt i k → Le b (x i N).lower))) := fun i hi a ha =>
          (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim
            (fun e => Exists.intro (FiniteRatio.max B a) (And.intro
              (FiniteRatio.le_max_right _ _) (And.intro
                (fun _ g => Eq.subst (motive := fun j => Lt zero ((alternating j).mul
                    (value r (FiniteRatio.max B a))))
                  (Nat.add_left_cancel (n := i) (m := Nat.zero) (e.trans g.symm))
                  (FiniteRatio.lt_congr (equivalent_refl _)
                    (rationalRingLaws.symm (rationalRingLaws.one_mul _))
                    (hB _ (FiniteRatio.le_max_left _ _)).left))
                (fun l => False.elim (Nat.lt_irrefl k
                  (Eq.subst (motive := fun t => Nat.lt t k) e l))))))
            (fun l => Exists.intro (x i N).lower (And.intro (ha l) (And.intro
              (fun j => Nat.casesOn (motive := fun j => Eq (i.add j) k →
                  Lt zero ((alternating j).mul (value r (x i N).lower))) j
                (fun e => False.elim (Nat.lt_irrefl k
                  (Eq.subst (motive := fun t => Nat.lt t k) e l)))
                (fun j e => sign_neg ((hN i l N (Nat.le_refl N)).left j
                  ((Nat.succ_add i j).trans e) _ (mem_lower _))))
              (fun _ => FiniteRatio.le_refl _))))
        have roots : ∀ i, Nat.lt i k.succ → Exists (fun z => And (IsRoot r z) (And
            (∀ j, Eq (i.add j) k → StaysAbove (fun t => (alternating j).mul (value p t)) z)
            (And (Nat.lt i k → Precedes z (x i)) (∀ i', Eq i i'.succ → Precedes (x i') z)))) :=
          fun i hi => (start i hi).elim (fun a ha => (finish i hi a ha.right.right).elim
            (fun b hb =>
              let j := k.sub i
              have ej : Eq (i.add j) k := Nat.add_sub_of_le (Nat.le_of_lt_succ hi)
              have sa := ha.left j ej
              have sb := hb.right.left j ej
              (exists_root_of_signs (q := p) (p := r) (K := RatioInterval.mk a b) hb.left
                  (alternating_cases j) sa sb hr w).elim (fun z hz =>
                Exists.intro z (And.intro hz.left (And.intro
                  (fun _ e => Eq.subst (motive := fun j =>
                      StaysAbove (fun t => (alternating j).mul (value p t)) z)
                    (Nat.add_left_cancel (ej.trans e.symm)) hz.right.right)
                  (And.intro
                    (fun l => (hz.left.exists_upper_lt (fun m => (hz.right.left m).right)
                        (ne_zero_of_sign (Or.inl sb))).elim (fun _ hm =>
                      precedes_of_levels hz.left.isDyadic.nested (h.root i l).isDyadic.nested
                        (FiniteRatio.lt_of_lt_of_le hm (hb.right.right l))))
                    (fun i' e =>
                      have l : Nat.lt i' k := Nat.lt_of_succ_lt_succ
                        (Eq.subst (motive := fun t => Nat.lt t k.succ) e hi)
                      (hz.left.exists_lt_lower (fun m => (hz.right.left m).left)
                          (ne_zero_of_sign (Or.inr sa))).elim (fun _ hm =>
                        precedes_of_levels (h.root i' l).isDyadic.nested hz.left.isDyadic.nested
                          (FiniteRatio.lt_of_le_of_lt (ha.right.left i' e) hm)))))))))
        (exists_function (fun _ => RatioInterval.point zero) k.succ roots).elim (fun z hz =>
          have between : ∀ i, Nat.lt i k →
              And (Precedes (z i) (x i)) (Precedes (x i) (z i.succ)) := fun i hi =>
            And.intro ((hz i (Nat.le.step hi)).right.right.left hi)
              ((hz i.succ (Nat.succ_lt_succ hi)).right.right.right i rfl)
          Exists.intro z (And.intro
            (SeparatedRoots.mk (fun i hi => (hz i hi).left)
              (fun i hi =>
                have l : Nat.lt i k := Nat.lt_of_succ_lt_succ hi
                have hx := (h.root i l).isDyadic
                (between i l).left.trans (hz i (Nat.le.step l)).left.isDyadic.nested hx.ordered
                  hx.nested (hz i.succ hi).left.isDyadic.nested (between i l).right)
              (fun i j e => (hz i (Nat.lt_of_le_of_lt (Nat.le_add_right i j)
                  (Eq.subst (motive := Nat.lt (i.add j)) ((Nat.succ_add i j).symm.trans e)
                    (Nat.le_refl _)))).right.left j
                (Nat.succ.inj ((Nat.succ_add i j).symm.trans e)))
              (h.right.recurrence c d) (h.left.recurrence (alternating_cases k) c d))
            between)))))

end Omega.RatioPolynomial

/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Precedes
public import OmegaMath.Arithmetic.RootIsolation.SignAtRoot
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Recurrence

/-!
Omega original.

Real roots found at a strict change of sign, when `p' q - p q'` has a positive lower bound at the
rational points. At a root where `p` rises the polynomial `q` is positive, and where `p` falls it is
negative. So the sign of `q` at a root of `p` can be read from the signs of `p` at two rational
points on both sides.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same)
open FiniteRatio (Le Lt Equivalent zero one equivalent_refl equivalent_symm equivalent_trans
  lt_iff_not_le)
open Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5)
open RatioInterval (Mem Inside Rises mem_lower mem_upper mem_of_inside mem_iff_of_ordered)
open RatioInterval.Sequence (bisect)

/-- Near the real number `x` the function `f` stays above a positive number: this holds at all
rational points of the intervals of `x` from some level on. -/
def StaysAbove (f : FiniteRatio → FiniteRatio) (x : Nat → RatioInterval) : Prop :=
  Exists (fun δ => And (Lt zero δ) (Exists (fun N => ∀ k, Nat.le N k →
    ∀ t, Mem t (x k) → Le δ (f t))))

/-- Half of a positive ratio is smaller than the ratio. -/
theorem half_lt {c : FiniteRatio} (h : Lt zero c) : Lt c.half c :=
  FiniteRatio.lt_congr (equivalent_refl _) (FiniteRatio.half_add_half c)
    (FiniteRatio.lt_add_of_pos (FiniteRatio.half_pos h) c.half)

/-- A polynomial with a positive lower bound at the rational points has no real root. -/
theorem BoundedBelow.not_isRoot {f : List FiniteRatio} (h : BoundedBelow (value f))
    (x : Nat → RatioInterval) : Not (IsRoot f x) := fun hx =>
  h.elim (fun c hc => (hx.vanishes c.half (FiniteRatio.half_pos hc.left)).elim (fun N hN =>
    lt_iff_not_le.mp (half_lt hc.left) (FiniteRatio.le_trans (hc.right (x N).lower)
      (FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
        (hN N (Nat.le_refl N) _ (mem_lower _))))))

private theorem pos_of_mul_pos_of_neg {a b : FiniteRatio} (h : Lt zero (a.mul b))
    (hb : Le b zero) : Le a zero :=
  FiniteRatio.le_stable (fun n => lt_iff_not_le.mp h
    (FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.mul_zero a)
      (FiniteRatio.mul_le_mul_of_nonneg_left
        (FiniteRatio.le_of_lt (lt_iff_not_le.mpr n)) hb)))

/-- At a real root of `p`, found by intervals across which `p` passes from below zero to above zero,
the polynomial `q` is positive, provided that `p' q - p q'` has a positive lower bound. -/
theorem staysAbove_of_rises {q p : List FiniteRatio} {z : Nat → RatioInterval}
    (hz : IsRoot p z) (rise : ∀ k, Rises (value p) (z k))
    (wide : ∀ k, Lt (z k).lower (z k).upper) (hp : Not (Same ratios p List.nil))
    (w : BoundedBelow (value (wronskian q p))) : StaysAbove (value q) z :=
  let l := polynomialsLaws
  let s := rationalRingLaws
  let p' := derivative p
  let q' := derivative q
  have none : Not (IsRoot (wronskian q p) z) := w.not_isRoot z
  have first : ∀ u v : List FiniteRatio, IsRoot u z →
      Same ratios (wronskian q p) (polynomials.add (polynomials.mul v u)
        (polynomials.mul (polynomials.neg q') p)) → False := fun _ v hu e =>
    none ((hu.combination hz v (polynomials.neg q')).of_same (l.symm e))
  (hz.isRoot_or_avoidsZero hp q).elim
    (fun hq => False.elim (first q p' hq (prove polynomials l (.cons p (.cons q (.cons p'
        (.cons q' (.nil polynomials))))) ((e2.mul e1).sub (e0.mul e3))
      ((e2.mul e1).add (e3.neg.mul e0)) rfl)))
    (fun hq => (hz.isRoot_or_avoidsZero hp p').elim
      (fun hd => False.elim (first p' q hd (prove polynomials l (.cons p (.cons q (.cons p'
          (.cons q' (.nil polynomials))))) ((e2.mul e1).sub (e0.mul e3))
        ((e1.mul e2).add (e3.neg.mul e0)) rfl)))
      (fun hd => hq.elim (fun i hi => hd.elim (fun j hj => w.elim (fun c hc =>
        have range : ∀ m, Nat.le i m → ∀ t, Mem t (z m) →
            And (Le (horner q (z i)).lower (value q t)) (Le (value q t) (horner q (z i)).upper) :=
          fun m hm _ ht => (mem_iff_of_ordered (ordered_horner q (z i))).mp (value_mem_horner q
            (mem_of_inside (hz.isDyadic.ordered m) (hz.isDyadic.nested i m hm) ht))
        hi.elim
          (fun above => Exists.intro (horner q (z i)).lower (And.intro above.left
            (Exists.intro i (fun m hm _ ht => (range m hm _ ht).left))))
          (fun below =>
            ((hz.of_divides (CommRingOps.Divides.mul_right l p q')).vanishes c.half
              (FiniteRatio.half_pos hc.left)).elim (fun n hn =>
              let m := Nat.max (Nat.max i j) n
              have mi : Nat.le i m :=
                Nat.le_trans (Nat.le_max_left i j) (Nat.le_max_left _ n)
              have mj : Nat.le j m :=
                Nat.le_trans (Nat.le_max_right i j) (Nat.le_max_left _ n)
              have falling : ∀ t, Mem t (z m) → Le (value p' t) zero := fun t ht =>
                have small : Le ((value p t).mul (value q' t)).neg c.half :=
                  FiniteRatio.le_trans (FiniteRatio.neg_le_abs _)
                    (FiniteRatio.le_congr (FiniteRatio.abs_congr (value_mul p q' t))
                      (equivalent_refl _) (hn m (Nat.le_max_right _ n) t ht))
                have large : Le c (((value p' t).mul (value q t)).add
                    ((value p t).mul (value q' t)).neg) :=
                  FiniteRatio.le_congr (equivalent_refl c) (value_wronskian q p t) (hc.right t)
                have positive : Lt zero ((value p' t).mul (value q t)) :=
                  lt_iff_not_le.mpr (fun no => lt_iff_not_le.mp (half_lt hc.left)
                    (FiniteRatio.le_trans large (FiniteRatio.le_congr (equivalent_refl _)
                      (s.zero_add c.half) (FiniteRatio.add_le_add no small))))
                pos_of_mul_pos_of_neg positive (FiniteRatio.le_trans (range m mi t ht).right
                  (FiniteRatio.le_of_lt below.right))
              have o := hz.isDyadic.ordered m
              have down : Le (value p (z m).upper) (value p (z m).lower) :=
                value_le_value_of_derivativeAt_nonpos p o (fun t hl hu =>
                  falling t ((mem_iff_of_ordered o).mpr (And.intro hl hu)))
              have up : Le (value p (z m).lower) (value p (z m).upper) :=
                FiniteRatio.le_trans (rise m).left (rise m).right
              have inside := hz.isDyadic.nested j m mj
              have ml := mem_of_inside o inside (mem_lower (z m))
              have mu := mem_of_inside o inside (mem_upper (z m))
              have back : Le (z m).upper (z m).lower :=
                (strictlyMonotone_of_avoidsZero p hj).elim
                  (fun inc => (inc _ _ mu ml).mpr down) (fun dec => (dec _ _ mu ml).mpr up)
              False.elim (lt_iff_not_le.mp (wide m) back))))))))

/-! ### Changes of sign in both directions -/

/-- A nonzero value below zero and one above zero belong to different points. -/
private theorem lt_of_rise {p : List FiniteRatio} {K : RatioInterval}
    (o : RatioInterval.Ordered K) (hl : Lt (value p K.lower) zero)
    (hu : Lt zero (value p K.upper)) : Lt K.lower K.upper :=
  (FiniteRatio.equivalent_or_lt_of_le o).elim
    (fun e => False.elim (lt_iff_not_le.mp hu
      (FiniteRatio.le_congr (value_congr p e) (equivalent_refl _) hl.left))) (fun l => l)

private theorem exists_root_of_rise {q p : List FiniteRatio} {K : RatioInterval}
    (o : RatioInterval.Ordered K) (hl : Lt (value p K.lower) zero)
    (hu : Lt zero (value p K.upper)) (hp : Not (Same ratios p List.nil))
    (w : BoundedBelow (value (wronskian q p))) :
    Exists (fun z => And (IsRoot p z) (And (∀ k, Inside (z k) K) (StaysAbove (value q) z))) :=
  let s := RatioInterval.Sequence.shift (FiniteRatio.ceilLog2 K.width)
  let z := RatioInterval.Sequence.sample s (bisect (value p) K)
  have rise : ∀ k, Rises (value p) (z k) := fun k =>
    RatioInterval.Sequence.rises_bisect (And.intro hl.left hu.left) (s k)
  have root : IsRoot p z := IsRoot.mk
    (RatioInterval.Sequence.isDyadic_bisect _ o (FiniteRatio.le_twoPow_ceilLog2 _))
    (RatioInterval.Sequence.overlap_evaluate_zero (fun k => Or.inl (rise k)))
  have wide : ∀ k, Lt (z k).lower (z k).upper := fun k => FiniteRatio.sub_pos_iff.mp
    (FiniteRatio.lt_congr (equivalent_refl _)
      (equivalent_symm (RatioInterval.Sequence.width_bisect (value p) K (s k)))
      (FiniteRatio.mul_pos (FiniteRatio.sub_pos_iff.mpr (lt_of_rise o hl hu))
        (FiniteRatio.dyadic_pos _)))
  Exists.intro z (And.intro root (And.intro
    (fun _ => RatioInterval.Sequence.bisect_inside _ o _)
    (staysAbove_of_rises root rise wide hp w)))

/-- A function that stays above a positive number may be replaced by one with equal values. -/
theorem StaysAbove.congr {f g : FiniteRatio → FiniteRatio} {x : Nat → RatioInterval}
    (e : ∀ t, Equivalent (f t) (g t)) (h : StaysAbove f x) : StaysAbove g x :=
  h.elim (fun δ hδ => Exists.intro δ (And.intro hδ.left (hδ.right.elim (fun N hN =>
    Exists.intro N (fun k hk t ht =>
      FiniteRatio.le_congr (equivalent_refl δ) (e t) (hN k hk t ht))))))

/-- Across an ordered interval `K` the polynomial `p` changes its sign, from that of `-e` to that
of `e`, where `e` is `1` or `-1`. Then `p` has a real root inside `K` near which `q` has the sign of
`e`, provided that `p' q - p q'` has a positive lower bound. -/
theorem exists_root_of_signs {q p : List FiniteRatio} {K : RatioInterval}
    (o : RatioInterval.Ordered K) {e : FiniteRatio} (he : Or (Eq e one) (Eq e one.neg))
    (hl : Lt (e.mul (value p K.lower)) zero) (hu : Lt zero (e.mul (value p K.upper)))
    (hp : Not (Same ratios p List.nil)) (w : BoundedBelow (value (wronskian q p))) :
    Exists (fun z => And (IsRoot p z) (And (∀ k, Inside (z k) K)
      (StaysAbove (fun t => e.mul (value q t)) z))) :=
  let l := rationalRingLaws
  let P := polynomialsLaws
  have unit : ∀ v, Equivalent (one.mul v) v := l.one_mul
  have minus : ∀ f t, Equivalent (one.neg.mul (value f t)) (value (polynomials.neg f) t) :=
    fun f t => l.trans (l.neg_mul one (value f t))
      (l.trans (l.neg_congr (l.one_mul _)) (l.symm (value_neg f t)))
  he.elim
    (fun h => Eq.subst (motive := fun e => Lt (e.mul (value p K.lower)) zero →
        Lt zero (e.mul (value p K.upper)) → Exists (fun z => And (IsRoot p z)
          (And (∀ k, Inside (z k) K) (StaysAbove (fun t => e.mul (value q t)) z)))) h.symm
      (fun hl hu => (exists_root_of_rise o (FiniteRatio.lt_congr (unit _) (equivalent_refl _) hl)
          (FiniteRatio.lt_congr (equivalent_refl _) (unit _) hu) hp w).elim (fun z hz =>
        Exists.intro z (And.intro hz.left (And.intro hz.right.left
          (StaysAbove.congr (g := fun t => one.mul (value q t))
            (fun t => l.symm (unit (value q t))) hz.right.right))))) hl hu)
    (fun h => Eq.subst (motive := fun e => Lt (e.mul (value p K.lower)) zero →
        Lt zero (e.mul (value p K.upper)) → Exists (fun z => And (IsRoot p z)
          (And (∀ k, Inside (z k) K) (StaysAbove (fun t => e.mul (value q t)) z)))) h.symm
      (fun hl hu =>
        have twice : ∀ f, Same ratios (polynomials.neg (polynomials.neg f)) f := P.neg_neg
        have same : Same ratios (wronskian (polynomials.neg q) (polynomials.neg p))
            (wronskian q p) :=
          P.trans (P.sub_congr (P.mul_congr (derivative_neg p) (P.refl _))
              (P.mul_congr (P.refl _) (derivative_neg q)))
            (prove polynomials P (.cons p (.cons q (.cons (derivative p)
                (.cons (derivative q) (.nil polynomials)))))
              ((e2.neg.mul e1.neg).sub (e0.neg.mul e3.neg)) ((e2.mul e1).sub (e0.mul e3)) rfl)
        (exists_root_of_rise (q := polynomials.neg q) (p := polynomials.neg p) o
          (FiniteRatio.lt_congr (minus p _) (equivalent_refl _) hl)
          (FiniteRatio.lt_congr (equivalent_refl _) (minus p _) hu)
          (fun z => hp (P.trans (P.symm (twice p))
            (P.trans (P.neg_congr (b := List.nil) z) (P.refl List.nil))))
          (w.elim (fun c hc => Exists.intro c (And.intro hc.left (fun t =>
            FiniteRatio.le_congr (equivalent_refl c) (equivalent_symm (value_same same t))
              (hc.right t)))))).elim (fun z hz =>
          Exists.intro z (And.intro
            (hz.left.of_divides ⟨polynomials.neg polynomials.one,
              prove polynomials P (.cons p (.nil polynomials)) e0 (e0.neg.mul Expr.one.neg) rfl⟩)
            (And.intro hz.right.left
              (StaysAbove.congr (g := fun t => one.neg.mul (value q t))
                (fun t => l.symm (minus q t)) hz.right.right))))) hl hu)

/-! ### Position of a root -/

/-- If no interval of a real root of `p` reaches beyond the rational number `u`, and `p` is not zero
at `u`, then the intervals lie strictly to the left of `u` from some level on. -/
theorem IsRoot.exists_upper_lt {p : List FiniteRatio} {z : Nat → RatioInterval} (hz : IsRoot p z)
    {u : FiniteRatio} (h : ∀ k, Le (z k).upper u)
    (hu : Not (Equivalent (value p u) FiniteRatio.zero)) :
    Exists (fun k => Lt (z k).upper u) :=
  have pos : Lt FiniteRatio.zero (value p u).abs := FiniteRatio.abs_pos hu
  (hz.vanishes (value p u).abs.half (FiniteRatio.half_pos pos)).elim (fun N hN =>
    Exists.intro N (lt_iff_not_le.mpr (fun g => lt_iff_not_le.mp (half_lt pos)
      (hN N (Nat.le_refl N) u ((mem_iff_of_ordered (hz.isDyadic.ordered N)).mpr
        (And.intro (FiniteRatio.le_trans (hz.isDyadic.ordered N) (h N)) g))))))

/-- If all intervals of a real root of `p` lie to the right of the rational number `u`, and `p` is
not zero at `u`, then the intervals lie strictly to the right of `u` from some level on. -/
theorem IsRoot.exists_lt_lower {p : List FiniteRatio} {z : Nat → RatioInterval} (hz : IsRoot p z)
    {u : FiniteRatio} (h : ∀ k, Le u (z k).lower)
    (hu : Not (Equivalent (value p u) FiniteRatio.zero)) :
    Exists (fun k => Lt u (z k).lower) :=
  have pos : Lt FiniteRatio.zero (value p u).abs := FiniteRatio.abs_pos hu
  (hz.vanishes (value p u).abs.half (FiniteRatio.half_pos pos)).elim (fun N hN =>
    Exists.intro N (lt_iff_not_le.mpr (fun g => lt_iff_not_le.mp (half_lt pos)
      (hN N (Nat.le_refl N) u ((mem_iff_of_ordered (hz.isDyadic.ordered N)).mpr
        (And.intro g (FiniteRatio.le_trans (h N) (hz.isDyadic.ordered N))))))))

end Omega.RatioPolynomial

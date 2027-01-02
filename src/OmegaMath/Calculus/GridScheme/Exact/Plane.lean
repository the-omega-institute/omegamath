/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.Expression
public import OmegaMath.Calculus.GridScheme.Exact.Flow
public import OmegaMath.Calculus.GridScheme.Exact.Order
public import OmegaMath.Calculus.GridScheme.Exact.Wave

/-!
Omega original.

Expressions in two variables `t` and `x` as exact solutions of grid schemes. For a fixed rational
`t` such an expression is an expression in `x`, and conversely, and both have the same value at
`(t, x)`. If the computed enclosures of its derivatives in `t` and in `x` near every grid point have
common bounds, then its values are samples of a solution with Taylor constants computed from these
bounds, for the wave equation and for the curvature flow of graphs.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one natDiv ofNat ofInt)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr add_le_add)
open RatioInterval (Inside Ordered point inside_trans inside_refl)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber (Near Equal ring ringLaws ofRatio)
open Integral (StreamExtension)
open Integral.StreamExtension
open GridScheme (TaylorNear RealWaveSamples RealCurvatureSamples ofNat_succ ofInt_succ ofInt_pred)
open GridScheme (eqv_of_certificate le_of_certificate)

/-! ### Expressions in two variables -/

/-- An expression in the variables `t` and `x` over the symbols `S`. -/
inductive PlaneExpression (S : Type) : Type where
  | const (c : FiniteRatio)
  | time
  | place
  | add (a b : PlaneExpression S)
  | mul (a b : PlaneExpression S)
  | neg (a : PlaneExpression S)
  | apply (s : S) (e : PlaneExpression S)

namespace PlaneExpression

variable {S : Type}

/-- The expression in `x` for a fixed value of `t`. -/
def atTime (e : PlaneExpression S) (t : FiniteRatio) : Expression S :=
  PlaneExpression.rec (motive := fun _ => Expression S) Expression.const (Expression.const t)
    Expression.var (fun _ _ a b => Expression.add a b) (fun _ _ a b => Expression.mul a b)
    (fun _ a => Expression.neg a) (fun s _ a => Expression.apply s a) e

/-- The expression in `t` for a fixed value of `x`. -/
def atPlace (e : PlaneExpression S) (x : FiniteRatio) : Expression S :=
  PlaneExpression.rec (motive := fun _ => Expression S) Expression.const Expression.var
    (Expression.const x) (fun _ _ a b => Expression.add a b) (fun _ _ a b => Expression.mul a b)
    (fun _ a => Expression.neg a) (fun s _ a => Expression.apply s a) e

end PlaneExpression

private theorem overlap_compose {E E' D D' : RatioInterval} {G : StreamExtension E}
    {G' : StreamExtension E'} {F : StreamExtension D} {F' : StreamExtension D'} {x y : FiniteRatio}
    (g : ∀ p, Inside (point p) E → Inside (point p) E' →
      RatioInterval.Sequence.Overlap (G.value p) (G'.value p))
    (hx : Inside (point x) D) (hy : Inside (point y) D')
    (a : RatioInterval.Sequence.Overlap (F.value x) (F'.value y)) (s : F.StaysIn D E)
    (s' : F'.StaysIn D' E') (h : Ordered D → Ordered E) (h' : Ordered D' → Ordered E') :
    RatioInterval.Sequence.Overlap ((G.compose F h).value x) ((G'.compose F' h').value y) :=
  fun n =>
    have c := (F.confine E).convergent_value hx
    have c' := (F'.confine E').convergent_value hy
    have i : Inside ((F.confine E).value x n) E :=
      Integral.confineInterval_inside (h (domain_ordered (RatioInterval.ordered_point x) hx)) _
    have i' : Inside ((F'.confine E').value y n) E' :=
      Integral.confineInterval_inside (h' (domain_ordered (RatioInterval.ordered_point y) hy)) _
    have near := RatioInterval.Sequence.overlap_trans_of_convergent c.nested
      (F.convergent_value hx) c'.nested (F.overlap_confine (inside_refl D) s hx)
      (RatioInterval.Sequence.overlap_trans_of_convergent (F.nested_value hx)
        (F'.convergent_value hy) c'.nested a (RatioInterval.Sequence.overlap_symm
          (F'.overlap_confine (inside_refl D') s' hy)))
    (RatioInterval.Sequence.common_inside (c.ordered n) (c'.ordered n) (near n)).elim (fun p hp =>
      RatioInterval.Sequence.overlap_mono
        (g p (inside_trans hp.left i) (inside_trans hp.right i') n)
        ((G.map n).inside (point p) _ (RatioInterval.ordered_point p) hp.left i)
        ((G'.map n).inside (point p) _ (RatioInterval.ordered_point p) hp.right i'))

namespace Library

variable {L : Library} {k k' : Nat} {D D' : RatioInterval} {t x : FiniteRatio} {r s : RealNumber}

private theorem overlap_plane (o : Ordered D) (o' : Ordered D') (hx : Inside (point x) D)
    (ht : Inside (point t) D') (e : PlaneExpression L.Symbol) :
    Eq (L.check k D (e.atTime t)) Bool.true → Eq (L.check k' D' (e.atPlace x)) Bool.true →
      RatioInterval.Sequence.Overlap ((L.value k D (e.atTime t)).value x)
        ((L.value k' D' (e.atPlace x)).value t) :=
  have self (c : FiniteRatio) : RatioInterval.Overlap (point c) (point c) :=
    And.intro (FiniteRatio.le_refl c) (FiniteRatio.le_refl c)
  PlaneExpression.rec (motive := fun e => Eq (L.check k D (e.atTime t)) Bool.true →
      Eq (L.check k' D' (e.atPlace x)) Bool.true →
        RatioInterval.Sequence.Overlap ((L.value k D (e.atTime t)).value x)
          ((L.value k' D' (e.atPlace x)).value t))
    (fun c _ _ _ => self c) (fun _ _ _ => self t) (fun _ _ _ => self x)
    (fun _ _ iha ihb h h' n => RatioInterval.overlap_add
      (iha (Bool.and_parts h).left (Bool.and_parts h').left n)
      (ihb (Bool.and_parts h).right (Bool.and_parts h').right n))
    (fun _ _ iha ihb h h' n => RatioInterval.overlap_mul
      (iha (Bool.and_parts h).left (Bool.and_parts h').left n)
      (ihb (Bool.and_parts h).right (Bool.and_parts h').right n))
    (fun _ ih h h' n => And.intro (FiniteRatio.neg_le_neg (ih h h' n).right)
      (FiniteRatio.neg_le_neg (ih h h' n).left))
    (fun s q ih h h' =>
      have p := Bool.and_parts h
      have p' := Bool.and_parts h'
      let Q := L.value k D (q.atTime t)
      let Q' := L.value k' D' (q.atPlace x)
      Eq.subst (motive := fun V : StreamExtension D => RatioInterval.Sequence.Overlap (V.value x)
          ((L.value k' D' (.apply s (q.atPlace x))).value t)) (value_apply p.right).symm
        (Eq.subst (motive := fun V : StreamExtension D' => RatioInterval.Sequence.Overlap
            (((L.extension s (Q.range k) p.right).compose Q (Q.ordered_range k)).value x)
            (V.value t))
          (value_apply p'.right).symm
          (overlap_compose (L.overlap s p.right p'.right) hx ht (ih p.left p'.left)
            (Q.staysIn_range k o) (Q'.staysIn_range k' o') (Q.ordered_range k)
            (Q'.ordered_range k')))) e

/-- **One value.** The expression in `x` for the fixed `t` at `x` and the expression in `t` for the
fixed `x` at `t` have the same value, if both pass their checks on some intervals around the
points. -/
theorem plane_value {e : PlaneExpression L.Symbol} (o : Ordered D) (o' : Ordered D')
    (hx : Inside (point x) D) (ht : Inside (point t) D')
    (check : Eq (L.check k D (e.atTime t)) Bool.true)
    (check' : Eq (L.check k' D' (e.atPlace x)) Bool.true) (v : L.IsValue (e.atTime t) x r)
    (w : L.IsValue (e.atPlace x) t s) : Equal r s :=
  ringLaws.trans (ringLaws.symm (v k D hx o check)) (ringLaws.trans
    (real_congr hx ht (overlap_plane o o' hx ht e check check')) (w k' D' ht o' check'))

/-! ### Samples -/

/-- The Taylor coefficients `r 0`, `r 1`, `r 2 / 2` and `r 3 / 6` for the derivatives `r 0, r 1, …`
of a function at a point. -/
def taylorCoefficients (r : Nat → RealNumber) (l : Nat) : RealNumber :=
  Nat.casesOn (motive := fun _ => RealNumber) l (r 0) (fun l =>
    Nat.casesOn (motive := fun _ => RealNumber) l (r 1) (fun l =>
      Nat.casesOn (motive := fun _ => RealNumber) l (ring.mul (r 2) (ofRatio (natDiv 1 2)))
        (fun _ => ring.mul (r 3) (ofRatio (natDiv 1 6)))))

/-- The numbers `a n i j` and `b n i j` are the derivatives of order `j ≤ 3` of the expression
`e(t, x)` in `x` and in `t` at the grid points `t = n k`, `x = i h`. -/
structure GridValues (L : Library) (e : PlaneExpression L.Symbol) (h k : FiniteRatio)
    (a b : Nat → Int → Nat → RealNumber) : Prop where
  /-- The derivatives in `x`. -/
  place : ∀ n i j, Nat.le j 3 →
    L.IsValue (L.iterated (e.atTime ((ofNat n).mul k)) j) ((ofInt i).mul h) (a n i j)
  /-- The derivatives in `t`. -/
  time : ∀ n i j, Nat.le j 3 →
    L.IsValue (L.iterated (e.atPlace ((ofInt i).mul h)) j) ((ofNat n).mul k) (b n i j)

/-- For the time `n k` an interval around the places `(i - 1) h`, `i h` and `(i + 1) h` on which the
computed enclosure of the derivative in `x` of order `l` lies in `[-M, M]`. -/
def ComputedPlace (L : Library) (e : PlaneExpression L.Symbol) (h k : FiniteRatio) (n : Nat)
    (i : Int) (l : Nat) (M : FiniteRatio) : Prop :=
  Exists (fun m => Exists (fun D => And (L.Computed m D (e.atTime ((ofNat n).mul k)) l M)
    (And (Inside (point ((ofInt i).mul h)) D) (And (Inside (point (((ofInt i).mul h).add h)) D)
      (Inside (point (((ofInt i).mul h).add h.neg)) D)))))

/-- For the place `i h` an interval around the times `n k` and `(n + 1) k` on which the computed
enclosure of the derivative in `t` of order `l` lies in `[-M, M]`. -/
def ComputedTime (L : Library) (e : PlaneExpression L.Symbol) (h k : FiniteRatio) (n : Nat)
    (i : Int) (l : Nat) (M : FiniteRatio) : Prop :=
  Exists (fun m => Exists (fun D => And (L.Computed m D (e.atPlace ((ofInt i).mul h)) l M)
    (And (Inside (point ((ofNat n).mul k)) D) (Inside (point (((ofNat n).mul k).add k)) D))))

variable {e : PlaneExpression L.Symbol} {h T M N K : FiniteRatio}
variable {a b : Nat → Int → Nat → RealNumber}

private theorem next_time (n : Nat) (k : FiniteRatio) :
    Equivalent ((ofNat n.succ).mul k) (((ofNat n).mul k).add k) :=
  let s := ofNat n
  (eqv_of_certificate (mul_congr (ofNat_succ n) (equivalent_refl k)) (prove rationalRing
      rationalRingLaws (.cons (ofNat n.succ) (.cons k (.cons s (Variables.nil rationalRing))))
      (.add (.mul e0 e1) (.mul (.add e2 .one) e1)) (.add (.add (.mul e2 e1) e1) (.mul e0 e1)) rfl))

private theorem next_place (i : Int) (h : FiniteRatio) :
    Equivalent ((ofInt (i.add Int.one)).mul h) (((ofInt i).mul h).add h) :=
  let x := ofInt i
  let y := ofInt (i.add Int.one)
  (eqv_of_certificate (mul_congr (ofInt_succ i) (equivalent_refl h)) (prove rationalRing
      rationalRingLaws (.cons y (.cons h (.cons x (Variables.nil rationalRing)))) (.add (.mul e0 e1)
      (.mul (.add e2 .one) e1)) (.add (.add (.mul e2 e1) e1) (.mul e0 e1)) rfl))

private theorem last_place (i : Int) (h : FiniteRatio) :
    Equivalent ((ofInt (i.sub Int.one)).mul h) (((ofInt i).mul h).add h.neg) :=
  let x := ofInt i
  let y := ofInt (i.sub Int.one)
  (eqv_of_certificate (mul_congr (ofInt_pred i) (equivalent_refl h)) (prove rationalRing
      rationalRingLaws (.cons y (.cons h (.cons x (Variables.nil rationalRing)))) (.add (.mul e0 e1)
      (.mul (.sub e2 .one) e1)) (.add (.add (.mul e2 e1) (.neg e1)) (.mul e0 e1)) rfl))

private theorem GridValues.same {l l' : Nat} {k : FiniteRatio} (v : L.GridValues e h k a b) {n :
    Nat}
    {i : Int} (p : L.ComputedPlace e h k n i l M) (q : L.ComputedTime e h k n i l' N) :
    Equal (a n i 0) (b n i 0) :=
  p.elim (fun _ hp => hp.elim (fun _ hD => q.elim (fun _ hq => hq.elim (fun _ hE =>
    plane_value hD.left.ordered hE.left.ordered hD.right.left hE.right.left hD.left.check
      hE.left.check (v.place n i 0 (Nat.zero_le 3)) (v.time n i 0 (Nat.zero_le 3))))))

private theorem GridValues.right {k : FiniteRatio} (v : L.GridValues e h k a b) {n : Nat} {i : Int}
    (p : L.ComputedPlace e h k n i 4 M) : TaylorNear h (((natDiv 1 24).mul M).mul (((h.mul h).mul
        h).mul h)) (a n i 0)
      (taylorCoefficients (a n i) 1) (taylorCoefficients (a n i) 2) (taylorCoefficients (a n i) 3)
      (a n ((i.add Int.one)) 0) :=
  p.elim (fun _ hp => hp.elim (fun _ hD => hD.left.taylorNear hD.right.left hD.right.right.left
    (v.place n i) ((v.place n ((i.add Int.one)) 0 (Nat.zero_le 3)).congr (next_place i h)
        (ringLaws.refl _))))

private theorem GridValues.left {k : FiniteRatio} (v : L.GridValues e h k a b) {n : Nat} {i : Int}
    (p : L.ComputedPlace e h k n i 4 M) : TaylorNear h.neg (((natDiv 1 24).mul M).mul
        (((h.mul h).mul h).mul h)) (a n i 0)
      (taylorCoefficients (a n i) 1) (taylorCoefficients (a n i) 2) (taylorCoefficients (a n i) 3)
      (a n ((i.sub Int.one)) 0) :=
  p.elim (fun _ hp => hp.elim (fun _ hD =>
    (hD.left.taylorNear hD.right.left hD.right.right.right (v.place n i)
      ((v.place n ((i.sub Int.one)) 0 (Nat.zero_le 3)).congr (last_place i h) (ringLaws.refl
          _))).congr (ringLaws.refl _)
      (ringLaws.refl _) (ringLaws.refl _) (ringLaws.refl _) (ringLaws.refl _)
      (prove rationalRing rationalRingLaws (.cons (natDiv 1 24) (.cons M (.cons h (Variables.nil
          rationalRing)))) (.mul (.mul e0 e1) (.mul (.mul (.mul (.neg e2) (.neg e2)) (.neg e2))
          (.neg e2))) (.mul (.mul e0 e1) (.mul (.mul (.mul e2 e2) e2) e2)) rfl)))

private theorem two_halves (r : RealNumber) :
    Equal (ring.add (ring.mul r (ofRatio (natDiv 1 2))) (ring.mul r (ofRatio (natDiv 1 2)))) r :=
  let c := natDiv 1 2
  ringLaws.trans (prove ring ringLaws (.cons r (.cons (ofRatio c) (Variables.nil ring)))
      (.add (.mul e0 e1) (.mul e0 e1)) (.mul e0 (.add e1 e1)) rfl)
    (ringLaws.trans (ringLaws.mul_congr (ringLaws.refl r)
      (ringLaws.trans (ringLaws.symm (RatioInterval.Sequence.RealNumber.ofRatio_isHom.map_add c c))
        (RatioInterval.Sequence.RealNumber.ofRatio_isHom.congr (rfl : Equivalent (c.add c) one))))
      (ringLaws.mul_one r))

private theorem now {k : FiniteRatio} (hk : Le zero k) {n : Nat} (hn : Le ((ofNat n.succ).mul k) T)
    :
    Le ((ofNat n).mul k) T :=
  FiniteRatio.le_trans (FiniteRatio.le_trans (le_of_certificate hk (prove rationalRing
      rationalRingLaws (.cons (ofNat n) (.cons k (Variables.nil rationalRing))) (.add (.mul e0 e1)
      e1) (.add (.add (.mul e0 e1) e1) .zero) rfl))
    (FiniteRatio.ge_of_equivalent (next_time n k))) hn

/-- **Samples of a wave equation from computed intervals.** Let `v(t, x)` be given by an expression
in two variables. Suppose that near every grid point of the line with `n h ≤ T` the computed
enclosure of the fourth derivative in `x` lies in `[-M, M]` and that of the fourth derivative in `t`
in `[-N, N]`. Then the values of the expression are samples with the Taylor constants `N / 24` in
time and `M / 24` in place, if the second derivatives satisfy `v_tt = v_xx + g` up to `K h²` at the
grid points. -/
theorem waveSamples_of_computed {g : Nat → Int → RealNumber} (v : L.GridValues e h h a b)
    (hh : Le zero h)
    (place : ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ i, L.ComputedPlace e h h n i 4 M)
    (time : ∀ n : Nat, Le ((ofNat n.succ).mul h) T → ∀ i, L.ComputedTime e h h n i 4 N)
    (equation : ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ i,
      Near (ring.sub (b n i 2) (ring.add (a n i 2) (g n i))) zero (K.mul (h.mul h))) :
    RealWaveSamples h T ((natDiv 1 24).mul N) ((natDiv 1 24).mul M) K (fun n i => a n i 0) g
      (fun n i => taylorCoefficients (b n i)) (fun n i => taylorCoefficients (a n i)) :=
  have same {n : Nat} (hn : Le ((ofNat n.succ).mul h) T) (i : Int) :
      And (Equal (b n i 0) (a n i 0)) (Equal (b n.succ i 0) (a n.succ i 0)) :=
    (time n hn i).elim (fun _ hp => hp.elim (fun _ hD =>
      have first := v.same (place n (now hh hn) i) (time n hn i)
      (place n.succ hn i).elim (fun _ hq => hq.elim (fun _ hE =>
        have inside : Inside (point ((ofNat n.succ).mul h)) _ := And.intro
          (FiniteRatio.le_trans hD.right.right.left
            (FiniteRatio.ge_of_equivalent (next_time n h)))
          (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (next_time n h))
            hD.right.right.right)
        And.intro (ringLaws.symm first) (ringLaws.symm (plane_value hE.left.ordered hD.left.ordered
          hE.right.left inside hE.left.check hD.left.check (v.place n.succ i 0 (Nat.zero_le 3))
          (v.time n.succ i 0 (Nat.zero_le 3))))))))
  have back (n : Nat) : Equivalent ((ofNat n).mul h) (((ofNat n.succ).mul h).add h.neg) :=
    let s := ofNat n
    (eqv_of_certificate (equivalent_symm (next_time n h)) (prove rationalRing rationalRingLaws
        (.cons s (.cons h (.cons (ofNat n.succ) (Variables.nil rationalRing)))) (.add (.mul e0 e1)
        (.mul e2 e1)) (.add (.add (.mul e2 e1) (.neg e1)) (.add (.mul e0 e1) e1)) rfl))
  { later := fun n hn i => (time n hn i).elim (fun _ hp => hp.elim (fun _ hD =>
      (hD.left.taylorNear hD.right.left hD.right.right (v.time n i)
        ((v.time n.succ i 0 (Nat.zero_le 3)).congr (next_time n h) (ringLaws.refl _))).congr
            (same hn i).left
        (ringLaws.refl _) (ringLaws.refl _) (ringLaws.refl _) (same hn i).right
        (equivalent_refl _)))
    earlier := fun n hn i => (time n hn i).elim (fun _ hp => hp.elim (fun _ hD =>
      have hx : Inside (point ((ofNat n.succ).mul h)) _ := And.intro
        (FiniteRatio.le_trans hD.right.right.left (FiniteRatio.ge_of_equivalent (next_time n h)))
        (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (next_time n h)) hD.right.right.right)
      have hb : Inside (point (((ofNat n.succ).mul h).add h.neg)) _ := And.intro
        (FiniteRatio.le_trans hD.right.left.left (FiniteRatio.le_of_equivalent (back n)))
        (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent (back n)) hD.right.left.right)
      (hD.left.taylorNear hx hb (v.time n.succ i)
        ((v.time n i 0 (Nat.zero_le 3)).congr (back n) (ringLaws.refl _))).congr (same hn i).right
        (ringLaws.refl _) (ringLaws.refl _) (ringLaws.refl _) (same hn i).left
        (prove rationalRing rationalRingLaws (.cons (natDiv 1 24) (.cons N (.cons h (Variables.nil
            rationalRing)))) (.mul (.mul e0 e1) (.mul (.mul (.mul (.neg e2) (.neg e2)) (.neg e2))
            (.neg e2))) (.mul (.mul e0 e1) (.mul (.mul (.mul e2 e2) e2) e2)) rfl)))
    right := fun n hn i => v.right (place n hn i)
    left := fun n hn i => v.left (place n hn i)
    equation := fun n hn i => (equation n hn i).congr (ringLaws.add_congr
      (ringLaws.symm (two_halves (b n i 2))) (ringLaws.neg_congr (ringLaws.add_congr
        (ringLaws.symm (two_halves (a n i 2))) (ringLaws.refl (g n i))))) }

/-- **Samples of the curvature flow from computed intervals.** Let `v(t, x)` be given by an
expression in two variables. Suppose that near every grid point of the line with `(n + 1) k ≤ T` the
computed enclosures of the derivatives of order two, three and four in `x` lie in `[-M₂, M₂]`,
`[-M₃, M₃]` and `[-M₄, M₄]`, and that of the second derivative in `t` in `[-N, N]`. Then the values
of the expression are samples with the Taylor constants `N / 2` in time and `M₄ / 24` in place and
the bounds `M₂ / 2` and `M₃ / 6` of the Taylor coefficients, if the derivatives satisfy
`v_t (1 + v_x²) = v_xx` up to `K h²` at the grid points. -/
theorem curvatureSamples_of_computed {k M₂ M₃ M₄ : FiniteRatio} (v : L.GridValues e h k a b)
    (hk : Le zero k)
    (second : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i, L.ComputedPlace e h k n i 2 M₂)
    (third : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i, L.ComputedPlace e h k n i 3 M₃)
    (fourth : ∀ n : Nat, Le ((ofNat n).mul k) T → ∀ i, L.ComputedPlace e h k n i 4 M₄)
    (time : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i, L.ComputedTime e h k n i 2 N)
    (equation : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i,
      Near (ring.sub (ring.mul (b n i 1) (ring.add ring.one (ring.mul (a n i 1) (a n i 1)))) (a n i
          2)) zero (K.mul (h.mul h))) :
    RealCurvatureSamples h k T ((natDiv 1 2).mul N) ((natDiv 1 24).mul M₄) K (M₂.mul (natDiv 1 2))
      (M₃.mul (natDiv 1 6)) (fun n i => a n i 0) (fun n i => b n i 1)
      (fun n i => taylorCoefficients (a n i)) :=
  have size (c : FiniteRatio) (hc : Le zero c) : Le (c).abs c :=
    FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg hc)
  have small {n : Nat} {i : Int} {l : Nat} {M c : FiniteRatio} (p : L.ComputedPlace e h k n i l M)
      (hl : Nat.le l 3) (hc : Le zero c) : Near (ring.mul (a n i l) (ofRatio c)) zero (M.mul c) :=
    p.elim (fun _ hp => hp.elim (fun _ hD =>
      ((hD.left.near hD.right.left (v.place n i l hl)).scale (size c hc)).same
        (FiniteRatio.zero_mul c) (equivalent_refl _)))
  { later := fun n hn i => (time n hn i).elim (fun _ hp => hp.elim (fun _ hD =>
      have inside : Inside (point ((ofNat n.succ).mul k)) _ := And.intro
        (FiniteRatio.le_trans hD.right.right.left (FiniteRatio.ge_of_equivalent (next_time n k)))
        (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (next_time n k)) hD.right.right.right)
      have next : Equal (b n.succ i 0) (a n.succ i 0) :=
        (fourth n.succ hn i).elim (fun _ hq => hq.elim (fun _ hE => ringLaws.symm
          (plane_value hE.left.ordered hD.left.ordered hE.right.left inside hE.left.check
            hD.left.check (v.place n.succ i 0 (Nat.zero_le 3)) (v.time n.succ i 0 (Nat.zero_le
                3)))))
      (hD.left.near_line hD.right.left hD.right.right (v.time n i 0 (Nat.zero_le 3)) (v.time n i 1
          (Nat.le_add_right 1 2))
        ((v.time n.succ i 0 (Nat.zero_le 3)).congr (next_time n k) (ringLaws.refl _))).congr
        (ringLaws.add_congr next (ringLaws.neg_congr (ringLaws.add_congr
          (ringLaws.symm (v.same (fourth n (now hk hn) i) (time n hn i))) (ringLaws.refl _))))))
    right := fun n hn i => v.right (fourth n (now hk hn) i)
    left := fun n hn i => v.left (fourth n (now hk hn) i)
    equation := fun n hn i => (equation n hn i).congr (ringLaws.add_congr (ringLaws.refl _)
      (ringLaws.neg_congr (ringLaws.symm (two_halves (a n i 2)))))
    second := fun n hn i => small (second n hn i) (Nat.le_succ 2) (FiniteRatio.natDiv_nonneg _ _)
    third := fun n hn i => small (third n hn i) (Nat.le_refl 3) (FiniteRatio.natDiv_nonneg _ _) }

end Library

/-! ### Intervals around grid points -/

/-- The interval `[x - h - 1, x + h + 1]`. -/
def gridNeighbourhood (x h : FiniteRatio) : RatioInterval := ⟨(x.sub (h.add one)), (x.add (h.add
    one))⟩

/-- This interval has a positive length. -/
theorem gridNeighbourhood_positive (x : FiniteRatio) (hh : Le zero h) :
    Lt (gridNeighbourhood x h).lower (gridNeighbourhood x h).upper :=
  have s : Lt x (x.add one) := FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one x
  FiniteRatio.lt_of_le_of_lt (le_of_certificate (add_le_add hh FiniteRatio.zero_le_one) (prove
      rationalRing rationalRingLaws (.cons x (.cons h (Variables.nil rationalRing))) (.add (.sub e0
      (.add e1 .one)) (.add e1 .one)) (.add e0 (.add .zero .zero)) rfl))
    (FiniteRatio.lt_of_lt_of_le s (le_of_certificate hh (prove rationalRing rationalRingLaws (.cons
        x (.cons h (Variables.nil rationalRing))) (.add (.add e0 .one) e1) (.add (.add e0 (.add e1
        .one)) .zero) rfl)))

/-- The points `x`, `x + h` and `x - h` lie in this interval. -/
theorem inside_gridNeighbourhood (x : FiniteRatio) (hh : Le zero h) :
    And (Inside (point x) (gridNeighbourhood x h)) (And (Inside (point (x.add h)) (gridNeighbourhood
        x h))
      (Inside (point (x.add h.neg)) (gridNeighbourhood x h))) :=
  have u := FiniteRatio.zero_le_one
  And.intro (And.intro (le_of_certificate (add_le_add hh u) (prove rationalRing rationalRingLaws
      (.cons x (.cons h (Variables.nil rationalRing))) (.add (.sub e0 (.add e1 .one)) (.add e1
      .one)) (.add e0 (.add .zero .zero)) rfl))
      (le_of_certificate (add_le_add hh u) (prove rationalRing rationalRingLaws (.cons x (.cons h
          (Variables.nil rationalRing))) (.add e0 (.add e1 .one)) (.add (.add e0 (.add e1 .one))
          (.add .zero .zero)) rfl)))
    (And.intro (And.intro (le_of_certificate (add_le_add hh (add_le_add hh u)) (prove rationalRing
        rationalRingLaws (.cons x (.cons h (Variables.nil rationalRing))) (.add (.sub e0 (.add e1
        .one)) (.add e1 (.add e1 .one))) (.add (.add e0 e1) (.add .zero (.add .zero .zero))) rfl))
        (le_of_certificate u (prove rationalRing rationalRingLaws (.cons x (.cons h (Variables.nil
            rationalRing))) (.add (.add e0 e1) .one) (.add (.add e0 (.add e1 .one)) .zero) rfl)))
      (And.intro (le_of_certificate u (prove rationalRing rationalRingLaws (.cons x (.cons h
          (Variables.nil rationalRing))) (.add (.sub e0 (.add e1 .one)) .one) (.add (.add e0
          (.neg e1)) .zero) rfl))
        (le_of_certificate (add_le_add hh (add_le_add hh u)) (prove rationalRing rationalRingLaws
            (.cons x (.cons h (Variables.nil rationalRing))) (.add (.add e0 (.neg e1)) (.add e1
            (.add e1 .one))) (.add (.add e0 (.add e1 .one)) (.add .zero (.add .zero .zero))) rfl))))

end Omega.Elementary

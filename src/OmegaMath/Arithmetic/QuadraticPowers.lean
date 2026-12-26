/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Nat.Basic
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.ContinuedFraction.Convergents
public import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Data.Ratio

/-!
Omega original.

The powers `(a + b√D)^(k+1) = p_k + q_k √D` for natural numbers `D`, `a`, `b`: the norm of a power,
the cross products of consecutive fractions `p_k / q_k`, and geometric bounds for the products of
consecutive denominators, all in natural numbers.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic.QuadraticPowers

open Omega.Arithmetic.ContinuedFraction (Convergent)

/-- The numerator `p` and denominator `q` of `(a + b√D)^(k+1) = p + q√D`,
computed by repeated multiplication by `a + b√D`. -/
def approximant (D a b k : Nat) : Convergent :=
  Nat.rec (motive := fun _ => Convergent) ⟨a, b⟩
    (fun _ x => ⟨(a.mul x.numerator).add ((D.mul b).mul x.denominator),
      (b.mul x.numerator).add (a.mul x.denominator)⟩) k

/-- The fraction at index `k` lies below `√D` and the next one above it, with the exact gaps of the
cross products and of the two norms, for `c = D b² - a²`. -/
structure Ascending (D a b c k : Nat) : Prop where
  gap : Eq (((approximant D a b k).numerator.mul (approximant D a b k.succ).denominator).add
      (b.mul (c.pow k.succ)))
    ((approximant D a b k.succ).numerator.mul (approximant D a b k).denominator)
  below : Eq (((approximant D a b k).numerator.mul (approximant D a b k).numerator).add
      (c.pow k.succ))
    (D.mul ((approximant D a b k).denominator.mul (approximant D a b k).denominator))
  above : Eq ((D.mul ((approximant D a b k.succ).denominator.mul
      (approximant D a b k.succ).denominator)).add (c.pow k.succ.succ))
    ((approximant D a b k.succ).numerator.mul (approximant D a b k.succ).numerator)

/-- The fraction at index `k` lies above `√D` and the next one below it, with the exact gaps of the
cross products and of the two norms, for `c = D b² - a²`. -/
structure Descending (D a b c k : Nat) : Prop where
  gap : Eq (((approximant D a b k.succ).numerator.mul (approximant D a b k).denominator).add
      (b.mul (c.pow k.succ)))
    ((approximant D a b k).numerator.mul (approximant D a b k.succ).denominator)
  above : Eq ((D.mul ((approximant D a b k).denominator.mul
      (approximant D a b k).denominator)).add (c.pow k.succ))
    ((approximant D a b k).numerator.mul (approximant D a b k).numerator)
  below : Eq (((approximant D a b k.succ).numerator.mul (approximant D a b k.succ).numerator).add
      (c.pow k.succ.succ))
    (D.mul ((approximant D a b k.succ).denominator.mul (approximant D a b k.succ).denominator))

section Linear

private theorem mul_linear (x s y c z : Nat) :
    Eq (x.mul ((s.mul y).add (c.mul z))) ((s.mul (x.mul y)).add (c.mul (x.mul z))) :=
  (Nat.mul_add x (s.mul y) (c.mul z)).trans
    (Eq.map₂ Nat.add (Nat.mul_left_comm x s y) (Nat.mul_left_comm x c z))

private theorem linear_mul (x s y c z : Nat) :
    Eq (((s.mul y).add (c.mul z)).mul x) ((s.mul (y.mul x)).add (c.mul (z.mul x))) :=
  (Nat.add_mul (s.mul y) (c.mul z) x).trans
    (Eq.map₂ Nat.add (Nat.mul_assoc s y x) (Nat.mul_assoc c z x))

private theorem lt_of_add_eq {x w y : Nat} (h : Eq (x.add w) y) (hw : Nat.lt Nat.zero w) :
    Nat.lt x y :=
  Eq.subst (motive := fun z => Nat.lt x z) h (Nat.add_le_add_left hw x)

/-- One step of `X'' = s X' + c X` multiplies a gap of cross products by `c`
and reverses its direction. -/
private theorem gap_step (s c m m' m'' w P : Nat)
    (hl : Eq m ((s.mul P).add (c.mul m'))) (hr : Eq m'' ((s.mul P).add (c.mul w))) (g : Nat)
    (h : Eq (m'.add g) w) : Eq (m.add (c.mul g)) m'' :=
  (congrArg (fun x : Nat => x.add (c.mul g)) hl).trans
    ((Nat.add_assoc (s.mul P) (c.mul m') (c.mul g)).trans
      ((congrArg (s.mul P).add ((Nat.mul_add c m' g).symm.trans (congrArg c.mul h))).trans hr.symm))

/-- Shifting two strictly ordered multiples by the same amount keeps the order. -/
private theorem mediant_lt {s x y : Nat} (r : Nat) (hs : Nat.lt Nat.zero s) (hxy : Nat.lt x y) :
    Nat.lt ((s.mul x).add r) ((s.mul y).add r) :=
  Eq.subst (motive := fun z => Nat.le z ((s.mul y).add r)) (Nat.succ_add (s.mul x) r)
    (Nat.add_le_add_right (Nat.mul_lt_mul_of_pos_left hxy hs) r)

private theorem lt_congr {x x' y y' : Nat} (hx : Eq x x') (hy : Eq y y') (l : Nat.lt x' y') :
    Nat.lt x y :=
  Eq.subst (motive := fun z => Nat.lt z y) hx.symm
    (Eq.subst (motive := Nat.lt x') hy.symm l)

private theorem power_pos {c : Nat} (hc : Nat.lt Nat.zero c) (k : Nat) :
    Nat.lt Nat.zero (c.pow k) :=
  Nat.rec (motive := fun k => Nat.lt Nat.zero (c.pow k)) Nat.zero_lt_one
    (fun _ ih => Arithmetic.mul_pos ih hc) k

end Linear

section Recurrence

variable (D a b c : Nat)

private def p (k : Nat) : Nat := (approximant D a b k).numerator
private def q (k : Nat) : Nat := (approximant D a b k).denominator

variable (h : Eq ((a.mul a).add c) (D.mul (b.mul b)))
include h

/-- `D b q' = a p' + c p`. -/
private theorem denominator_relation (k : Nat) :
    Eq ((D.mul b).mul (q D a b k.succ))
      ((a.mul (p D a b k.succ)).add (c.mul (p D a b k))) :=
  let P := p D a b k
  let Q := q D a b k
  let d := D.mul b
  have first : Eq (d.mul (b.mul P)) ((a.mul (a.mul P)).add (c.mul P)) :=
    (Nat.mul_assoc d b P).symm.trans
      ((congrArg (fun x : Nat => x.mul P) ((Nat.mul_assoc D b b).trans h.symm)).trans
        ((Nat.add_mul (a.mul a) c P).trans
          (congrArg (fun x : Nat => x.add (c.mul P)) (Nat.mul_assoc a a P))))
  (Nat.mul_add d (b.mul P) (a.mul Q)).trans
    ((Eq.map₂ Nat.add first (Nat.mul_left_comm d a Q)).trans
      ((Nat.add_right_comm (a.mul (a.mul P)) (c.mul P) (a.mul (d.mul Q))).trans
        (congrArg (fun x : Nat => x.add (c.mul P)) (Nat.mul_add a (a.mul P) (d.mul Q)).symm)))

/-- `b p' = a q' + c q`. -/
private theorem numerator_relation (k : Nat) :
    Eq (b.mul (p D a b k.succ))
      ((a.mul (q D a b k.succ)).add (c.mul (q D a b k))) :=
  let P := p D a b k
  let Q := q D a b k
  let d := D.mul b
  have second : Eq (b.mul (d.mul Q)) ((a.mul (a.mul Q)).add (c.mul Q)) :=
    (Nat.mul_assoc b d Q).symm.trans
      ((congrArg (fun x : Nat => x.mul Q)
        ((Nat.mul_comm b d).trans ((Nat.mul_assoc D b b).trans h.symm))).trans
        ((Nat.add_mul (a.mul a) c Q).trans
          (congrArg (fun x : Nat => x.add (c.mul Q)) (Nat.mul_assoc a a Q))))
  (Nat.mul_add b (a.mul P) (d.mul Q)).trans
    ((Eq.map₂ Nat.add (Nat.mul_left_comm b a P) second).trans
      ((Nat.add_assoc (a.mul (b.mul P)) (a.mul (a.mul Q)) (c.mul Q)).symm.trans
        (congrArg (fun x : Nat => x.add (c.mul Q)) (Nat.mul_add a (b.mul P) (a.mul Q)).symm)))

/-- `p'' = 2a p' + c p`. -/
private theorem numerator_recurrence (k : Nat) :
    Eq (p D a b k.succ.succ)
      (((a.add a).mul (p D a b k.succ)).add (c.mul (p D a b k))) :=
  let x := a.mul (p D a b k.succ)
  (congrArg x.add (denominator_relation D a b c h k)).trans
    ((Nat.add_assoc x x (c.mul (p D a b k))).symm.trans
      (congrArg (fun y : Nat => y.add (c.mul (p D a b k)))
        (Nat.add_mul a a (p D a b k.succ)).symm))

/-- `q'' = 2a q' + c q`. -/
private theorem denominator_recurrence (k : Nat) :
    Eq (q D a b k.succ.succ)
      (((a.add a).mul (q D a b k.succ)).add (c.mul (q D a b k))) :=
  let x := a.mul (q D a b k.succ)
  (congrArg (fun y : Nat => y.add x) (numerator_relation D a b c h k)).trans
    ((Nat.add_right_comm x (c.mul (q D a b k)) x).trans
      (congrArg (fun y : Nat => y.add (c.mul (q D a b k)))
        (Nat.add_mul a a (q D a b k.succ)).symm))

/-- `p q'' = 2a (p q') + c (p q)`, for any multiplier `x` in place of `p`. -/
private theorem mul_denominator (x k : Nat) :
    Eq (x.mul (q D a b k.succ.succ))
      (((a.add a).mul (x.mul (q D a b k.succ))).add (c.mul (x.mul (q D a b k)))) :=
  (congrArg x.mul (denominator_recurrence D a b c h k)).trans
    (mul_linear x (a.add a) (q D a b k.succ) c (q D a b k))

private theorem numerator_mul (x k : Nat) :
    Eq ((p D a b k.succ.succ).mul x)
      (((a.add a).mul ((p D a b k.succ).mul x)).add (c.mul ((p D a b k).mul x))) :=
  (congrArg (fun y : Nat => y.mul x) (numerator_recurrence D a b c h k)).trans
    (linear_mul x (a.add a) (p D a b k.succ) c (p D a b k))

private def Rising (k : Nat) : Prop :=
  Eq (((p D a b k).mul (q D a b k.succ)).add (b.mul (c.pow k.succ)))
    ((p D a b k.succ).mul (q D a b k))

private def Falling (k : Nat) : Prop :=
  Eq (((p D a b k.succ).mul (q D a b k)).add (b.mul (c.pow k.succ)))
    ((p D a b k).mul (q D a b k.succ))

omit h in
private theorem gap_power (k : Nat) :
    Eq (c.mul (b.mul (c.pow k.succ))) (b.mul (c.pow k.succ.succ)) :=
  (Nat.mul_left_comm c b (c.pow k.succ)).trans
    (congrArg b.mul (Nat.mul_comm c (c.pow k.succ)))

private theorem rising_zero : Rising D a b c Nat.zero :=
  let d := D.mul b
  have power : Eq (b.mul (c.pow Nat.zero.succ)) (c.mul b) :=
    (congrArg b.mul (Nat.pow_one c)).trans (Nat.mul_comm b c)
  have left : Eq (a.mul ((b.mul a).add (a.mul b)))
      ((a.mul (a.mul b)).add (a.mul (a.mul b))) :=
    (Nat.mul_add a (b.mul a) (a.mul b)).trans
      (congrArg (fun x : Nat => (a.mul x).add (a.mul (a.mul b))) (Nat.mul_comm b a))
  have right : Eq (((a.mul a).add (d.mul b)).mul b)
      ((a.mul (a.mul b)).add ((a.mul (a.mul b)).add (c.mul b))) :=
    (Nat.add_mul (a.mul a) (d.mul b) b).trans
      (Eq.map₂ Nat.add (Nat.mul_assoc a a b)
        ((congrArg (fun x : Nat => x.mul b) ((Nat.mul_assoc D b b).trans h.symm)).trans
          ((Nat.add_mul (a.mul a) c b).trans
            (congrArg (fun x : Nat => x.add (c.mul b)) (Nat.mul_assoc a a b)))))
  (Eq.map₂ Nat.add left power).trans
    ((Nat.add_assoc (a.mul (a.mul b)) (a.mul (a.mul b)) (c.mul b)).trans right.symm)

private theorem falling_of_rising (k : Nat) (e : Rising D a b c k) : Falling D a b c k.succ :=
  (congrArg ((p D a b k.succ.succ).mul (q D a b k.succ)).add (gap_power b c k).symm).trans
    (gap_step (a.add a) c _ _ _ _ _ (numerator_mul D a b c h (q D a b k.succ) k)
      (mul_denominator D a b c h (p D a b k.succ) k) _ e)

private theorem rising_of_falling (k : Nat) (e : Falling D a b c k) : Rising D a b c k.succ :=
  (congrArg ((p D a b k.succ).mul (q D a b k.succ.succ)).add (gap_power b c k).symm).trans
    (gap_step (a.add a) c _ _ _ _ _ (mul_denominator D a b c h (p D a b k.succ) k)
      (numerator_mul D a b c h (q D a b k.succ) k) _ e)

private theorem rising_even (n : Nat) : Rising D a b c (Nat.zero.succ.succ.mul n) :=
  Nat.rec (motive := fun n => Rising D a b c (Nat.zero.succ.succ.mul n))
    (rising_zero D a b c h)
    (fun _ ih => rising_of_falling D a b c h _ (falling_of_rising D a b c h _ ih)) n

/-- `p'² = (a p p' + a D q q') + c D q²` and `D q'² = (a p p' + a D q q') + c p²`. -/
private theorem squares_step (k : Nat) :
    let mixed := (a.mul ((p D a b k).mul (p D a b k.succ))).add
      (a.mul ((D.mul (q D a b k)).mul (q D a b k.succ)))
    And (Eq ((p D a b k.succ).mul (p D a b k.succ))
        (mixed.add (c.mul (D.mul ((q D a b k).mul (q D a b k))))))
      (Eq (D.mul ((q D a b k.succ).mul (q D a b k.succ)))
        (mixed.add (c.mul ((p D a b k).mul (p D a b k))))) :=
  let P := p D a b k
  let Q := q D a b k
  let P' := p D a b k.succ
  let Q' := q D a b k.succ
  let d := D.mul b
  let S := a.mul (P.mul P')
  let T := a.mul ((D.mul Q).mul Q')
  have square : Eq (P'.mul P') ((S.add T).add (c.mul (D.mul (Q.mul Q)))) :=
    have tail : Eq ((d.mul Q).mul P') (T.add (c.mul (D.mul (Q.mul Q)))) :=
      (congrArg (fun x : Nat => x.mul P') (Nat.mul_right_comm D b Q)).trans
        ((Nat.mul_assoc (D.mul Q) b P').trans
          ((congrArg (D.mul Q).mul (numerator_relation D a b c h k)).trans
            ((mul_linear (D.mul Q) a Q' c Q).trans
              (congrArg (fun x : Nat => T.add (c.mul x)) (Nat.mul_assoc D Q Q)))))
    (Nat.add_mul (a.mul P) (d.mul Q) P').trans
      ((Eq.map₂ Nat.add (Nat.mul_assoc a P P') tail).trans
        (Nat.add_assoc S T (c.mul (D.mul (Q.mul Q)))).symm)
  have scaled : Eq (D.mul (Q'.mul Q')) ((S.add T).add (c.mul (P.mul P))) :=
    have head : Eq (D.mul ((b.mul P).mul Q')) (S.add (c.mul (P.mul P))) :=
      (Nat.mul_assoc D (b.mul P) Q').symm.trans
        ((congrArg (fun x : Nat => x.mul Q')
          ((Nat.mul_assoc D b P).symm.trans (Nat.mul_comm d P))).trans
          ((Nat.mul_assoc P d Q').trans
            ((congrArg P.mul (denominator_relation D a b c h k)).trans
              (mul_linear P a P' c P))))
    have tail : Eq (D.mul ((a.mul Q).mul Q')) T :=
      (Nat.mul_assoc D (a.mul Q) Q').symm.trans
        ((congrArg (fun x : Nat => x.mul Q') (Nat.mul_left_comm D a Q)).trans
          (Nat.mul_assoc a (D.mul Q) Q'))
    (congrArg D.mul (Nat.add_mul (b.mul P) (a.mul Q) Q')).trans
      ((Nat.mul_add D ((b.mul P).mul Q') ((a.mul Q).mul Q')).trans
        ((Eq.map₂ Nat.add head tail).trans (Nat.add_right_comm S (c.mul (P.mul P)) T)))
  And.intro square scaled

private def NormBelow (k : Nat) : Prop :=
  Eq (((p D a b k).mul (p D a b k)).add (c.pow k.succ))
    (D.mul ((q D a b k).mul (q D a b k)))

private def NormAbove (k : Nat) : Prop :=
  Eq ((D.mul ((q D a b k).mul (q D a b k))).add (c.pow k.succ))
    ((p D a b k).mul (p D a b k))

omit h in
private theorem norm_shift (c s u v w g : Nat) (r : Eq (u.add g) v)
    (x : Eq w (s.add (c.mul v))) :
    Eq ((s.add (c.mul u)).add (g.mul c)) w :=
  (Nat.add_assoc s (c.mul u) (g.mul c)).trans
    ((congrArg s.add ((congrArg (c.mul u).add (Nat.mul_comm g c)).trans
      ((Nat.mul_add c u g).symm.trans (congrArg c.mul r)))).trans x.symm)

private theorem above_of_below (k : Nat) (e : NormBelow D a b c k) : NormAbove D a b c k.succ :=
  (congrArg (fun x : Nat => x.add (c.pow k.succ.succ)) (squares_step D a b c h k).right).trans
    (norm_shift c _ _ _ _ _ e (squares_step D a b c h k).left)

private theorem below_of_above (k : Nat) (e : NormAbove D a b c k) : NormBelow D a b c k.succ :=
  (congrArg (fun x : Nat => x.add (c.pow k.succ.succ)) (squares_step D a b c h k).left).trans
    (norm_shift c _ _ _ _ _ e (squares_step D a b c h k).right)

private theorem below_even (n : Nat) : NormBelow D a b c (Nat.zero.succ.succ.mul n) :=
  Nat.rec (motive := fun n => NormBelow D a b c (Nat.zero.succ.succ.mul n))
    ((congrArg (a.mul a).add (Nat.pow_one c)).trans h)
    (fun _ ih => below_of_above D a b c h _ (above_of_below D a b c h _ ih)) n

omit h in
private theorem width_pos {b c : Nat} (hb : Nat.lt Nat.zero b) (hc : Nat.lt Nat.zero c) (k : Nat) :
    Nat.lt Nat.zero (b.mul (c.pow k)) := Arithmetic.mul_pos hb (power_pos hc k)

/-- Assume `a² + c = D b²`. If `c` is positive, so is `b`. -/
theorem second_pos (hc : Nat.lt Nat.zero c) : Nat.lt Nat.zero b :=
  Nat.pos_of_ne_zero (fun e =>
    have zero : Eq (D.mul (b.mul b)) Nat.zero :=
      congrArg (fun x : Nat => D.mul (x.mul x)) e
    Nat.lt_irrefl Nat.zero (Eq.subst (motive := Nat.lt Nat.zero) (h.trans zero)
      (Nat.le_trans hc (Nat.le_add_left c (a.mul a)))))

omit h in
/-- For positive `a` and `b` every denominator is positive. -/
theorem denominator_pos (ha : Nat.lt Nat.zero a) (hb : Nat.lt Nat.zero b) (k : Nat) :
    Nat.lt Nat.zero (approximant D a b k).denominator :=
  Nat.rec (motive := fun k => Nat.lt Nat.zero (q D a b k)) hb
    (fun k ih => Nat.le_trans (Arithmetic.mul_pos ha ih)
      (Nat.le_add_left (a.mul (q D a b k)) (b.mul (p D a b k)))) k

/-- Assume `a² + c = D b²`. If the fraction at one index is below `√D`, the next one is above. -/
theorem Ascending.next {k : Nat} (e : Ascending D a b c k) : Descending D a b c k.succ :=
  Descending.mk (falling_of_rising D a b c h k e.gap) e.above (below_of_above D a b c h _ e.above)

/-- Assume `a² + c = D b²`. If the fraction at one index is above `√D`, the next one is below. -/
theorem Descending.next {k : Nat} (e : Descending D a b c k) : Ascending D a b c k.succ :=
  Ascending.mk (rising_of_falling D a b c h k e.gap) e.below (above_of_below D a b c h _ e.below)

/-- Assume `a² + c = D b²`. At every index the two consecutive fractions lie on opposite sides of
`√D`, with exact gaps. -/
theorem ascending_or_descending (k : Nat) :
    Or (Ascending D a b c k) (Descending D a b c k) :=
  Nat.rec (motive := fun k => Or (Ascending D a b c k) (Descending D a b c k))
    (have e := below_even D a b c h Nat.zero
     Or.inl (Ascending.mk (rising_zero D a b c h) e (above_of_below D a b c h _ e)))
    (fun _ ih => ih.elim (fun e => Or.inr (Ascending.next D a b c h e))
      (fun e => Or.inl (Descending.next D a b c h e))) k

/-- Assume `a² + c = D b²` with positive `a` and `c`. A fraction below `√D` is strictly below the
fraction two places later. -/
theorem Ascending.two_steps (ha : Nat.lt Nat.zero a) (hc : Nat.lt Nat.zero c) {k : Nat}
    (e : Ascending D a b c k) :
    Nat.lt ((approximant D a b k).numerator.mul (approximant D a b k.succ.succ).denominator)
      ((approximant D a b k.succ.succ).numerator.mul (approximant D a b k).denominator) :=
  lt_congr (mul_denominator D a b c h (p D a b k) k) (numerator_mul D a b c h (q D a b k) k)
    (mediant_lt (c.mul ((p D a b k).mul (q D a b k)))
      (Nat.le_trans ha (Nat.le_add_right a a))
      (lt_of_add_eq e.gap (width_pos (second_pos D a b c h hc) hc _)))

/-- Assume `a² + c = D b²` with positive `a` and `c`. A fraction above `√D` is strictly above the
fraction two places later. -/
theorem Descending.two_steps (ha : Nat.lt Nat.zero a) (hc : Nat.lt Nat.zero c) {k : Nat}
    (e : Descending D a b c k) :
    Nat.lt ((approximant D a b k.succ.succ).numerator.mul (approximant D a b k).denominator)
      ((approximant D a b k).numerator.mul (approximant D a b k.succ.succ).denominator) :=
  lt_congr (numerator_mul D a b c h (q D a b k) k) (mul_denominator D a b c h (p D a b k) k)
    (mediant_lt (c.mul ((p D a b k).mul (q D a b k)))
      (Nat.le_trans ha (Nat.le_add_right a a))
      (lt_of_add_eq e.gap (width_pos (second_pos D a b c h hc) hc _)))

/-- Assume `a² + c = D b²`. The norm `p_k² - D q_k²` alternates in sign and has absolute
value `c^(k+1)`; the two parts are the cases `k = 2n` and `k = 2n + 1`. -/
theorem norm_alternates (n : Nat) :
    let x := approximant D a b
    let e := Nat.zero.succ.succ.mul n
    And (Eq (((x e).numerator.mul (x e).numerator).add (c.pow e.succ))
        (D.mul ((x e).denominator.mul (x e).denominator)))
      (Eq ((D.mul ((x e.succ).denominator.mul (x e.succ).denominator)).add (c.pow e.succ.succ))
        ((x e.succ).numerator.mul (x e.succ).numerator)) :=
  And.intro (below_even D a b c h n) (above_of_below D a b c h _ (below_even D a b c h n))

/-- Assume `a² + c = D b²`. The cross products of `x_k` and `x_{k+1}` differ by exactly
`b c^(k+1)`, in alternating order; the two parts are the cases `k = 2n` and `k = 2n + 1`. -/
theorem cross_determinant_alternates (n : Nat) :
    let x := approximant D a b
    let e := Nat.zero.succ.succ.mul n
    And (Eq (((x e).numerator.mul (x e.succ).denominator).add (b.mul (c.pow e.succ)))
        ((x e.succ).numerator.mul (x e).denominator))
      (Eq (((x e.succ.succ).numerator.mul (x e.succ).denominator).add
          (b.mul (c.pow e.succ.succ)))
        ((x e.succ).numerator.mul (x e.succ.succ).denominator)) :=
  And.intro (rising_even D a b c h n) (falling_of_rising D a b c h _ (rising_even D a b c h n))

/-- The factor `4a² + c` gained by the denominator over two steps. -/
private def rate : Nat := ((a.add a).mul (a.add a)).add c

omit h in
private theorem first_denominator : Eq (q D a b Nat.zero.succ) ((a.add a).mul b) :=
  (congrArg (fun x : Nat => x.add (a.mul b)) (Nat.mul_comm b a)).trans (Nat.add_mul a a b).symm

omit h in
private theorem rate_mul (x : Nat) :
    Eq ((rate a c).mul x) (((a.add a).mul ((a.add a).mul x)).add (c.mul x)) :=
  (Nat.add_mul ((a.add a).mul (a.add a)) c x).trans
    (congrArg (fun y : Nat => y.add (c.mul x)) (Nat.mul_assoc (a.add a) (a.add a) x))

private theorem denominator_growth (k : Nat) :
    Nat.le ((a.add a).mul (q D a b k)) (q D a b k.succ) :=
  Nat.rec (motive := fun k => Nat.le ((a.add a).mul (q D a b k)) (q D a b k.succ))
    (Eq.subst (motive := Nat.le ((a.add a).mul b)) (first_denominator D a b).symm (Nat.le_refl _))
    (fun k _ => Eq.subst (motive := Nat.le ((a.add a).mul (q D a b k.succ)))
      (denominator_recurrence D a b c h k).symm (Nat.le_add_right _ _)) k

private theorem two_step_growth (k : Nat) :
    Nat.le ((rate a c).mul (q D a b k)) (q D a b k.succ.succ) :=
  Eq.subst (motive := fun x => Nat.le x (q D a b k.succ.succ)) (rate_mul a c (q D a b k)).symm
    (Eq.subst (motive := Nat.le _) (denominator_recurrence D a b c h k).symm
      (Nat.add_le_add_right (Nat.mul_le_mul_left (a.add a) (denominator_growth D a b c h k)) _))

private def product (k : Nat) : Nat := (q D a b k).mul (q D a b k.succ)

omit h in
private theorem product_factor (k r : Nat) :
    Eq ((product D a b k).mul r) ((q D a b k.succ).mul (r.mul (q D a b k))) :=
  (congrArg (fun x : Nat => x.mul r) (Nat.mul_comm (q D a b k) (q D a b k.succ))).trans
    ((Nat.mul_assoc (q D a b k.succ) (q D a b k) r).trans
      (congrArg (q D a b k.succ).mul (Nat.mul_comm (q D a b k) r)))

private def bound (k : Nat) : Nat := ((a.add a).mul (b.mul b)).mul ((rate a c).pow k)

omit h in
private theorem bound_step (k : Nat) :
    Eq (bound a b c k.succ) ((bound a b c k).mul (rate a c)) :=
  (Nat.mul_assoc ((a.add a).mul (b.mul b)) ((rate a c).pow k) (rate a c)).symm

omit h in
private theorem bound_zero : Eq (bound a b c Nat.zero) (product D a b Nat.zero) :=
  (Nat.mul_one ((a.add a).mul (b.mul b))).trans
    ((Nat.mul_left_comm (a.add a) b b).trans
      (congrArg b.mul (first_denominator D a b).symm))

private theorem bound_le (k : Nat) : Nat.le (bound a b c k) (product D a b k) :=
  Nat.rec (motive := fun k => Nat.le (bound a b c k) (product D a b k))
    (Eq.subst (motive := Nat.le (bound a b c Nat.zero)) (bound_zero D a b c) (Nat.le_refl _))
    (fun k ih => Eq.subst (motive := fun x => Nat.le x (product D a b k.succ))
      (bound_step a b c k).symm
      (Nat.le_trans (Nat.mul_le_mul_right (rate a c) ih)
        (Eq.subst (motive := fun x => Nat.le x (product D a b k.succ))
          (product_factor D a b k (rate a c)).symm
          (Nat.mul_le_mul_left (q D a b k.succ) (two_step_growth D a b c h k))))) k

omit h in
/-- An exact two-step gain carries equality from one index to the next. -/
private theorem bound_eq_step (k : Nat) (e : Eq (q D a b k.succ.succ) ((rate a c).mul (q D a b k)))
    (ih : Eq (bound a b c k) (product D a b k)) :
    Eq (bound a b c k.succ) (product D a b k.succ) :=
  (bound_step a b c k).trans
    ((congrArg (fun x : Nat => x.mul (rate a c)) ih).trans
      ((product_factor D a b k (rate a c)).trans (congrArg (q D a b k.succ).mul e.symm)))

private theorem gain_of_ratio (k : Nat)
    (e : Eq (q D a b k.succ) ((a.add a).mul (q D a b k))) :
    Eq (q D a b k.succ.succ) ((rate a c).mul (q D a b k)) :=
  (denominator_recurrence D a b c h k).trans
    ((congrArg (fun x : Nat => ((a.add a).mul x).add (c.mul (q D a b k))) e).trans
      (rate_mul a c (q D a b k)).symm)

private theorem bound_lt (ha : Nat.lt Nat.zero a) (hc : Nat.lt Nat.zero c) (k : Nat) :
    Nat.lt (bound a b c k.succ.succ) (product D a b k.succ.succ) :=
  let s := a.add a
  have hb := second_pos D a b c h hc
  have hs : Nat.lt Nat.zero s := Nat.le_trans ha (Nat.le_add_right a a)
  have ratio : Nat.lt (s.mul (q D a b k.succ)) (q D a b k.succ.succ) :=
    lt_of_add_eq (denominator_recurrence D a b c h k).symm
      (Arithmetic.mul_pos hc (denominator_pos D a b ha hb k))
  have gain : Nat.lt ((rate a c).mul (q D a b k.succ)) (q D a b k.succ.succ.succ) :=
    lt_congr (rate_mul a c (q D a b k.succ)) (denominator_recurrence D a b c h k.succ)
      (mediant_lt (c.mul (q D a b k.succ)) hs ratio)
  Eq.subst (motive := fun x => Nat.lt x (product D a b k.succ.succ)) (bound_step a b c k.succ).symm
    (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_right (rate a c) (bound_le D a b c h k.succ)))
      (Eq.subst (motive := fun x => Nat.lt x (product D a b k.succ.succ))
        (product_factor D a b k.succ (rate a c)).symm
        (Nat.mul_lt_mul_of_pos_left gain (denominator_pos D a b ha hb k.succ.succ))))

private theorem bound_eq_of_degenerate (z : Or (Eq a Nat.zero) (Eq c Nat.zero)) (k : Nat) :
    Eq (bound a b c k) (product D a b k) :=
  have gain : ∀ k, Eq (q D a b k.succ.succ) ((rate a c).mul (q D a b k)) :=
    z.elim
      (fun e k =>
        have hs : Eq (a.add a) Nat.zero := congrArg (fun x : Nat => x.add x) e
        have vanish (x : Nat) : Eq ((a.add a).mul x) Nat.zero :=
          (congrArg (fun y : Nat => y.mul x) hs).trans (Nat.zero_mul x)
        (denominator_recurrence D a b c h k).trans
          ((congrArg (fun x : Nat => x.add (c.mul (q D a b k)))
            ((vanish (q D a b k.succ)).trans (vanish ((a.add a).mul (q D a b k))).symm)).trans
            (rate_mul a c (q D a b k)).symm))
      (fun e k => gain_of_ratio D a b c h k
        (Nat.rec (motive := fun k => Eq (q D a b k.succ) ((a.add a).mul (q D a b k)))
          (first_denominator D a b)
          (fun k _ => (denominator_recurrence D a b c h k).trans
            (congrArg ((a.add a).mul (q D a b k.succ)).add
              ((congrArg (fun x : Nat => x.mul (q D a b k)) e).trans (Nat.zero_mul _)))) k))
  Nat.rec (motive := fun k => Eq (bound a b c k) (product D a b k)) (bound_zero D a b c)
    (fun k ih => bound_eq_step D a b c k (gain k) ih) k

/-- Assume `a² + c = D b²`. The product of consecutive denominators grows at least by the
factor `4a² + c` at each step from its initial value `2ab²`; equality holds exactly at the
first two indices or in the degenerate cases `a = 0` and `c = 0`. For `a > 0`, no larger
base is valid with this initial constant. -/
theorem sharp_denominator_modulus (k : Nat) :
    let x := approximant D a b
    let lower := ((a.add a).mul (b.mul b)).mul ((((a.add a).mul (a.add a)).add c).pow k)
    let widthDenominator := (x k).denominator.mul (x k.succ).denominator
    And (Nat.le lower widthDenominator)
      (Iff (Eq lower widthDenominator)
        (Or (Nat.le k Nat.zero.succ) (Or (Eq a Nat.zero) (Eq c Nat.zero)))) :=
  And.intro (bound_le D a b c h k)
    (Nat.rec (motive := fun k => Iff (Eq (bound a b c k) (product D a b k))
        (Or (Nat.le k Nat.zero.succ) (Or (Eq a Nat.zero) (Eq c Nat.zero))))
      (Iff.intro (fun _ => Or.inl (Nat.zero_le _)) (fun _ => bound_zero D a b c))
      (fun k _ => Nat.rec
        (motive := fun k => Iff (Eq (bound a b c k.succ) (product D a b k.succ))
          (Or (Nat.le k.succ Nat.zero.succ) (Or (Eq a Nat.zero) (Eq c Nat.zero))))
        (Iff.intro (fun _ => Or.inl (Nat.le_refl _))
          (fun _ => bound_eq_step D a b c Nat.zero
            (gain_of_ratio D a b c h Nat.zero (first_denominator D a b)) (bound_zero D a b c)))
        (fun k _ => Iff.intro
          (fun e => Or.inr ((Nat.eq_zero_or_pos a).elim Or.inl (fun ha =>
            (Nat.eq_zero_or_pos c).elim Or.inr (fun hc =>
              (Nat.lt_irrefl _ (Eq.subst (motive := Nat.lt (bound a b c k.succ.succ)) e.symm
                (bound_lt D a b c h ha hc k))).elim))))
          (fun o => o.elim
            (fun l => (Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ l)).elim)
            (fun z => bound_eq_of_degenerate D a b c h z k.succ.succ))) k) k)

/-- The larger factor `4a² + 2c`, which bounds the two-step growth from above. -/
private def upperRate : Nat := ((a.add a).mul (a.add a)).add (c.add c)

omit h in
private theorem upperRate_eq : Eq (upperRate a c) ((rate a c).add c) :=
  (Nat.add_assoc ((a.add a).mul (a.add a)) c c).symm

/-- `q₃ = (4a² + c) q₁ + c (2a q₀)`, at every index. -/
private theorem three_step (k : Nat) :
    Eq (q D a b k.succ.succ.succ)
      (((rate a c).mul (q D a b k.succ)).add (c.mul ((a.add a).mul (q D a b k)))) :=
  let s := a.add a
  let Q := q D a b k.succ
  (denominator_recurrence D a b c h k.succ).trans
    ((congrArg (fun x : Nat => x.add (c.mul Q)) (mul_denominator D a b c h s k)).trans
      ((Nat.add_right_comm (s.mul (s.mul Q)) (c.mul (s.mul (q D a b k))) (c.mul Q)).trans
        (congrArg (fun x : Nat => x.add (c.mul (s.mul (q D a b k)))) (rate_mul a c Q).symm)))

omit h in
private theorem upper_expand (x : Nat) :
    Eq (((rate a c).mul x).add (c.mul x)) ((upperRate a c).mul x) :=
  (Nat.add_mul (rate a c) c x).symm.trans
    (congrArg (fun y : Nat => y.mul x) (upperRate_eq a c).symm)

private def upperBound (k : Nat) : Nat :=
  (((a.add a).mul (b.mul b)).mul (rate a c)).mul ((upperRate a c).pow k)

omit h in
private theorem upper_step (k : Nat) :
    Eq (upperBound a b c k.succ) ((upperBound a b c k).mul (upperRate a c)) :=
  (Nat.mul_assoc _ ((upperRate a c).pow k) (upperRate a c)).symm

private theorem upper_zero : Eq (product D a b Nat.zero.succ) (upperBound a b c Nat.zero) :=
  (bound_eq_step D a b c Nat.zero (gain_of_ratio D a b c h Nat.zero (first_denominator D a b))
    (bound_zero D a b c)).symm.trans
    ((bound_step a b c Nat.zero).trans
      ((congrArg (fun x : Nat => x.mul (rate a c)) (Nat.mul_one ((a.add a).mul (b.mul b)))).trans
        (Nat.mul_one _).symm))

private theorem product_step_upper (k : Nat) :
    Nat.le (product D a b k.succ.succ) ((product D a b k.succ).mul (upperRate a c)) :=
  Eq.subst (motive := Nat.le _) (product_factor D a b k.succ (upperRate a c)).symm
    (Nat.mul_le_mul_left (q D a b k.succ.succ)
      (Eq.subst (motive := fun x => Nat.le x _) (three_step D a b c h k).symm
        (Eq.subst (motive := Nat.le _) (upper_expand a c (q D a b k.succ))
          (Nat.add_le_add_left (Nat.mul_le_mul_left c (denominator_growth D a b c h k)) _))))

private theorem product_le_upper (k : Nat) :
    Nat.le (product D a b k.succ) (upperBound a b c k) :=
  Nat.rec (motive := fun k => Nat.le (product D a b k.succ) (upperBound a b c k))
    (Eq.subst (motive := Nat.le _) (upper_zero D a b c h) (Nat.le_refl _))
    (fun k ih => Eq.subst (motive := Nat.le _) (upper_step a b c k).symm
      (Nat.le_trans (product_step_upper D a b c h k) (Nat.mul_le_mul_right (upperRate a c) ih))) k

private theorem upper_one :
    Eq (product D a b Nat.zero.succ.succ) (upperBound a b c Nat.zero.succ) :=
  have gain : Eq (q D a b Nat.zero.succ.succ.succ) ((upperRate a c).mul (q D a b Nat.zero.succ)) :=
    (three_step D a b c h Nat.zero).trans
      ((congrArg (fun x : Nat => ((rate a c).mul (q D a b Nat.zero.succ)).add (c.mul x))
        (first_denominator D a b).symm).trans (upper_expand a c _))
  (congrArg (q D a b Nat.zero.succ.succ).mul gain).trans
    ((product_factor D a b Nat.zero.succ (upperRate a c)).symm.trans
      ((congrArg (fun x : Nat => x.mul (upperRate a c)) (upper_zero D a b c h)).trans
        (upper_step a b c Nat.zero).symm))

private theorem product_lt_upper (ha : Nat.lt Nat.zero a) (hc : Nat.lt Nat.zero c) (k : Nat) :
    Nat.lt (product D a b k.succ.succ.succ) (upperBound a b c k.succ.succ) :=
  have hb := second_pos D a b c h hc
  have ratio : Nat.lt ((a.add a).mul (q D a b k.succ)) (q D a b k.succ.succ) :=
    lt_of_add_eq (denominator_recurrence D a b c h k).symm
      (Arithmetic.mul_pos hc (denominator_pos D a b ha hb k))
  have gain : Nat.lt (q D a b k.succ.succ.succ.succ) ((upperRate a c).mul (q D a b k.succ.succ)) :=
    lt_congr (three_step D a b c h k.succ) (upper_expand a c (q D a b k.succ.succ)).symm
      (Nat.add_le_add_left (Nat.mul_lt_mul_of_pos_left ratio hc) _)
  Eq.subst (motive := Nat.lt _) (upper_step a b c k.succ).symm
    (Nat.le_trans
      (Eq.subst (motive := Nat.lt _) (product_factor D a b k.succ.succ (upperRate a c)).symm
        (Nat.mul_lt_mul_of_pos_left gain (denominator_pos D a b ha hb k.succ.succ.succ)))
      (Nat.mul_le_mul_right (upperRate a c) (product_le_upper D a b c h k.succ)))

private theorem upper_eq_of_degenerate (z : Or (Eq a Nat.zero) (Eq c Nat.zero)) (k : Nat) :
    Eq (product D a b k.succ) (upperBound a b c k) :=
  Nat.rec (motive := fun k => Eq (product D a b k.succ) (upperBound a b c k)) (upper_zero D a b c h)
    (fun k ih =>
      have gain : Eq ((product D a b k.succ).mul (rate a c))
          ((product D a b k.succ).mul (upperRate a c)) :=
        z.elim
          (fun e =>
            have none : Eq (product D a b k.succ) Nat.zero :=
              (bound_eq_of_degenerate D a b c h (Or.inl e) k.succ).symm.trans
                ((congrArg (fun x : Nat =>
                    ((x.add x).mul (b.mul b)).mul ((rate a c).pow k.succ)) e).trans
                  ((congrArg (fun x : Nat => x.mul _) (Nat.zero_mul (b.mul b))).trans
                    (Nat.zero_mul _)))
            (congrArg (fun x : Nat => x.mul _) none).trans ((Nat.zero_mul _).trans
              ((congrArg (fun x : Nat => x.mul _) none).trans (Nat.zero_mul _)).symm))
          (fun e => congrArg (product D a b k.succ).mul
            ((congrArg (rate a c).add e).symm.trans (upperRate_eq a c).symm))
      (bound_eq_of_degenerate D a b c h z k.succ.succ).symm.trans
        ((bound_step a b c k.succ).trans
          ((congrArg (fun x : Nat => x.mul (rate a c))
              (bound_eq_of_degenerate D a b c h z k.succ)).trans
            (gain.trans ((congrArg (fun x : Nat => x.mul (upperRate a c)) ih).trans
              (upper_step a b c k).symm))))) k

/-- Assume `a² + c = D b²`. From index one on, the product of consecutive denominators
grows at most by the factor `4a² + 2c` at each step from its exact value `2ab²(4a² + c)`;
equality holds exactly for `k ≤ 1` or in the degenerate cases `a = 0` and `c = 0`. -/
theorem denominator_product_upper_bound (k : Nat) :
    let x := approximant D a b
    let upper := (((a.add a).mul (b.mul b)).mul (((a.add a).mul (a.add a)).add c)).mul
      ((((a.add a).mul (a.add a)).add (c.add c)).pow k)
    let widthDenominator := (x k.succ).denominator.mul (x k.succ.succ).denominator
    And (Nat.le widthDenominator upper)
      (Iff (Eq widthDenominator upper)
        (Or (Nat.le k Nat.zero.succ) (Or (Eq a Nat.zero) (Eq c Nat.zero)))) :=
  And.intro (product_le_upper D a b c h k)
    (Nat.rec (motive := fun k => Iff (Eq (product D a b k.succ) (upperBound a b c k))
        (Or (Nat.le k Nat.zero.succ) (Or (Eq a Nat.zero) (Eq c Nat.zero))))
      (Iff.intro (fun _ => Or.inl (Nat.zero_le _)) (fun _ => upper_zero D a b c h))
      (fun k _ => Nat.rec
        (motive := fun k => Iff (Eq (product D a b k.succ.succ) (upperBound a b c k.succ))
          (Or (Nat.le k.succ Nat.zero.succ) (Or (Eq a Nat.zero) (Eq c Nat.zero))))
        (Iff.intro (fun _ => Or.inl (Nat.le_refl _)) (fun _ => upper_one D a b c h))
        (fun k _ => Iff.intro
          (fun e => Or.inr ((Nat.eq_zero_or_pos a).elim Or.inl (fun ha =>
            (Nat.eq_zero_or_pos c).elim Or.inr (fun hc =>
              (Nat.lt_irrefl _ (Eq.subst (motive := Nat.lt (product D a b k.succ.succ.succ)) e.symm
                (product_lt_upper D a b c h ha hc k))).elim))))
          (fun o => o.elim
            (fun l => (Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ l)).elim)
            (fun z => upper_eq_of_degenerate D a b c h z k.succ.succ))) k) k)

end Recurrence

end Omega.Arithmetic.QuadraticPowers

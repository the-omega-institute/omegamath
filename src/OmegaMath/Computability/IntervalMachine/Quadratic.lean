/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.IntervalMachine.Arithmetic
public import OmegaMath.Arithmetic.RatioInterval.Sequence.QuadraticPowers

/-!
Omega original.

Machines whose state is one fraction `p / q`: each step emits the interval between `p / q` and the
next fraction of the recurrence of `(a + b√D)^(k+1)`, and hands over the next fraction. For
`D = 2`, `a = b = 1` a start `p / q` gives nested intervals of width at most `2^-k` exactly when
`|p² - 2 q²| ≤ q (p + q)`.
-/

noncomputable section

@[expose] public section

namespace Omega.IntervalMachine

open Omega FiniteRatio
open Omega.Arithmetic.ContinuedFraction (Convergent)
open Omega.Arithmetic.QuadraticPowers (approximant)

/-- The fraction after `x`: multiplication of `p + q√D` by `a + b√D`. -/
def nextFraction (D a b : Nat) (x : Convergent) : Convergent :=
  ⟨(a.mul x.numerator).add ((D.mul b).mul x.denominator),
    (b.mul x.numerator).add (a.mul x.denominator)⟩

/-- The interval between a fraction and the next one. -/
def betweenFractions (D a b : Nat) (x : Convergent) : RatioInterval :=
  let y := nextFraction D a b x
  ⟨FiniteRatio.min (natDiv x.numerator x.denominator) (natDiv y.numerator y.denominator),
    FiniteRatio.max (natDiv x.numerator x.denominator) (natDiv y.numerator y.denominator)⟩

/-- The machine with the start `x` that emits the interval between the present fraction and the
next one and hands over the next one. -/
def quadratic (D a b : Nat) (x : Convergent) : Machine RatioInterval Convergent :=
  ⟨x, fun y => Prod.mk (betweenFractions D a b y) (Option.some (nextFraction D a b y))⟩

/-- Started in `a / b`, the machine reads out the intervals between the fractions of
`(a + b√D)^(k+1)`. -/
theorem reads_quadratic (D a b : Nat) :
    (quadratic D a b ⟨a, b⟩).Reads (RatioInterval.QuadraticPowers.interval D a b) := fun k =>
  let M := quadratic D a b ⟨a, b⟩
  have run : Eq (M.state k) (Option.some (approximant D a b k)) :=
    Nat.rec (motive := fun k => Eq (M.state k) (Option.some (approximant D a b k))) rfl
      (fun _ ih => congrArg M.advance ih) k
  congrArg (Option.map M.output) run

/-- For `D ≥ 2`, `a > 0` and `c = D b² - a² > 0`, the machine started in `a / b` is ordered, nested
and at most `2^-k` wide at step `k` exactly when `c ≤ 2ab`. -/
theorem isDyadic_quadratic_iff {D a b c : Nat} (h : Eq ((a.mul a).add c) (D.mul (b.mul b)))
    (ha : Nat.lt Nat.zero a) (hc : Nat.lt Nat.zero c) (hD : Nat.le Nat.one.succ D) :
    Iff (IsDyadic (quadratic D a b ⟨a, b⟩)) (Nat.le c ((a.add a).mul b)) :=
  (isDyadic_iff_of_reads (reads_quadratic D a b)).trans
    (RatioInterval.QuadraticPowers.isDyadic_interval_iff h ha hc hD)

/-- The machine of the Pell fractions, from the start `x`. -/
def pell (x : Convergent) : Machine RatioInterval Convergent :=
  quadratic Nat.one.succ Nat.one Nat.one x

/-! ### Natural number identities along the recurrence -/

private theorem next_den (x : Convergent) :
    Eq (nextFraction Nat.one.succ Nat.one Nat.one x).denominator
      (x.numerator.add x.denominator) :=
  (congrArg (fun n : Nat => n.add (Nat.one.mul x.denominator)) (Nat.one_mul x.numerator)).trans
    (congrArg x.numerator.add (Nat.one_mul x.denominator))

private theorem next_num (x : Convergent) :
    Eq (nextFraction Nat.one.succ Nat.one Nat.one x).numerator
      ((x.numerator.add x.denominator).add x.denominator) :=
  (congrArg (fun n : Nat => n.add (Nat.one.succ.mul x.denominator))
    (Nat.one_mul x.numerator)).trans ((congrArg x.numerator.add (Nat.two_mul x.denominator)).trans
      (Nat.add_assoc _ _ _).symm)

section

variable {p q r s t u : Nat} (hs : Eq s (p.add q)) (hr : Eq r (s.add q)) (hu : Eq u (r.add s))
  (ht : Eq t (u.add s))
include hs hr hu ht

omit hu ht in
private theorem outer_sum : Eq (r.add p) (s.add s) :=
  (congrArg (fun n : Nat => n.add p) hr).trans ((Nat.add_assoc s q p).trans
    (congrArg s.add ((Nat.add_comm q p).trans hs.symm)))

/-- The next determinant is the negative of the present one. -/
private theorem determinant : Eq ((r.mul u).add (p.mul s)) ((t.mul s).add (r.mul q)) :=
  let a := r.mul s
  let b := s.mul s
  have left : Eq (r.mul u) ((a.add (r.mul q)).add a) :=
    (congrArg r.mul hu).trans ((Nat.mul_add r r s).trans (congrArg (fun n : Nat => n.add a)
      ((congrArg r.mul hr).trans (Nat.mul_add r s q))))
  have right : Eq (t.mul s) ((a.add b).add b) :=
    (congrArg (fun n : Nat => n.mul s) ht).trans ((Nat.add_mul u s s).trans
      (congrArg (fun n : Nat => n.add b) ((congrArg (fun n : Nat => n.mul s) hu).trans
        (Nat.add_mul r s s))))
  have middle : Eq (a.add (p.mul s)) (b.add b) := (Nat.add_mul r p s).symm.trans
    ((congrArg (fun n : Nat => n.mul s) (outer_sum hs hr)).trans (Nat.add_mul s s s))
  (congrArg (fun n : Nat => n.add (p.mul s)) (left.trans (Nat.add_right_comm a (r.mul q) a))).trans
    ((Nat.add_right_comm (a.add a) (r.mul q) (p.mul s)).trans
      (congrArg (fun n : Nat => n.add (r.mul q)) ((Nat.add_assoc a a (p.mul s)).trans
        ((congrArg a.add middle).trans ((Nat.add_assoc a b b).symm.trans right.symm)))))

/-- The fraction `t / u` has numerator `2 r + p` and denominator `2 s + q`. -/
private theorem weights : And (Eq t ((r.add r).add p)) (Eq u ((s.add s).add q)) :=
  And.intro
    (ht.trans ((congrArg (fun n : Nat => n.add s) hu).trans ((Nat.add_assoc r s s).trans
      ((congrArg r.add (outer_sum hs hr).symm).trans (Nat.add_assoc r r p).symm))))
    (hu.trans ((congrArg (fun n : Nat => n.add s) hr).trans (Nat.add_right_comm s q s)))

omit hs hr hu ht in
private theorem double_left (a b : Nat) : Eq ((a.add a).mul b) ((a.mul b).add (a.mul b)) :=
  Nat.add_mul a a b

omit hs hr hu ht in
private theorem double_right (a b : Nat) : Eq (a.mul (b.add b)) ((a.mul b).add (a.mul b)) :=
  Nat.mul_add a b b

private theorem products : And
    (And (Eq (p.mul u) (((p.mul s).add (p.mul s)).add (p.mul q)))
      (Eq (t.mul q) (((r.mul q).add (r.mul q)).add (p.mul q))))
    (And (Eq (t.mul s) (((r.mul s).add (r.mul s)).add (p.mul s)))
      (Eq (r.mul u) (((r.mul s).add (r.mul s)).add (r.mul q)))) :=
  have w := weights hs hr hu ht
  have tm : ∀ n : Nat, Eq (t.mul n) (((r.mul n).add (r.mul n)).add (p.mul n)) := fun n =>
    (congrArg (fun m : Nat => m.mul n) w.left).trans ((Nat.add_mul (r.add r) p n).trans
      (congrArg (fun m : Nat => m.add (p.mul n)) (double_left r n)))
  have mu : ∀ n : Nat, Eq (n.mul u) (((n.mul s).add (n.mul s)).add (n.mul q)) := fun n =>
    (congrArg n.mul w.right).trans ((Nat.mul_add n (s.add s) q).trans
      (congrArg (fun m : Nat => m.add (n.mul q)) (double_right n s)))
  And.intro (And.intro (mu p) (tm q)) (And.intro (tm s) (mu r))

/-- `t / u` lies between `p / q` and `r / s`. -/
private theorem mediant_up (h : Nat.le (p.mul s) (r.mul q)) :
    And (Nat.le (p.mul u) (t.mul q)) (Nat.le (t.mul s) (r.mul u)) :=
  have e := products hs hr hu ht
  And.intro
    (Eq.subst (motive := fun n => Nat.le n (t.mul q)) e.left.left.symm
      (Eq.subst (motive := Nat.le _) e.left.right.symm
        (Nat.add_le_add_right (Nat.add_le_add h h) _)))
    (Eq.subst (motive := fun n => Nat.le n (r.mul u)) e.right.left.symm
      (Eq.subst (motive := Nat.le _) e.right.right.symm (Nat.add_le_add_left h _)))

private theorem mediant_down (h : Nat.le (r.mul q) (p.mul s)) :
    And (Nat.le (t.mul q) (p.mul u)) (Nat.le (r.mul u) (t.mul s)) :=
  have e := products hs hr hu ht
  And.intro
    (Eq.subst (motive := Nat.le (t.mul q)) e.left.left.symm
      (Eq.subst (motive := fun n => Nat.le n _) e.left.right.symm
        (Nat.add_le_add_right (Nat.add_le_add h h) _)))
    (Eq.subst (motive := Nat.le (r.mul u)) e.right.left.symm
      (Eq.subst (motive := fun n => Nat.le n _) e.right.right.symm (Nat.add_le_add_left h _)))

end

/-- If `a + c = b + d` and `d T ≤ c T + w`, then `2 a T ≤ 2 b T + 2 w`. -/
private theorem doubled {a b c d w v T : Nat} (e : Eq (a.add c) (b.add d))
    (h : Nat.le (d.mul T) ((c.mul T).add w)) (hv : Nat.le (w.add w) v) :
    Nat.le (a.mul (T.mul Nat.one.succ)) ((b.mul (T.mul Nat.one.succ)).add v) :=
  have two : ∀ n : Nat, Eq (n.mul (T.mul Nat.one.succ)) ((n.mul T).add (n.mul T)) := fun n =>
    (Nat.mul_assoc n T Nat.one.succ).symm.trans (Nat.mul_two (n.mul T))
  have sum : Eq ((a.mul T).add (c.mul T)) ((b.mul T).add (d.mul T)) :=
    (Nat.add_mul a c T).symm.trans ((congrArg (fun n : Nat => n.mul T) e).trans
      (Nat.add_mul b d T))
  have once : Nat.le (a.mul T) ((b.mul T).add w) := Nat.le_of_add_le_add_right (b := c.mul T)
    (Eq.subst (motive := fun n => Nat.le n _) sum.symm
      (Eq.subst (motive := Nat.le _) ((congrArg (b.mul T).add (Nat.add_comm (c.mul T) w)).trans
        (Nat.add_assoc (b.mul T) w (c.mul T)).symm) (Nat.add_le_add_left h (b.mul T))))
  Eq.subst (motive := fun n => Nat.le n _) (two a).symm
    (Eq.subst (motive := fun n => Nat.le _ (Nat.add n v)) (two b).symm
      (Nat.le_trans (Nat.add_le_add once once)
        (Eq.subst (motive := fun n => Nat.le n _)
          ((Nat.add_assoc _ _ _).symm.trans ((congrArg (fun n : Nat => n.add w)
            (Nat.add_right_comm (b.mul T) (b.mul T) w)).trans (Nat.add_assoc _ _ _)))
          (Nat.add_le_add_left hv _))))

/-! ### Widths of the intervals between two fractions -/

/-- `p / q ≤ r / s + 2^-k`, cleared of denominators. -/
private theorem le_add_dyadic_iff {p q r s k : Nat} (hq : Nat.lt Nat.zero q)
    (hs : Nat.lt Nat.zero s) :
    Iff (Le (natDiv p q) ((natDiv r s).add (dyadic k)))
      (Nat.le ((p.mul s).mul (Nat.one.succ.pow k))
        (((r.mul q).mul (Nat.one.succ.pow k)).add (q.mul s))) :=
  let T := Nat.one.succ.pow k
  have pos := Nat.two_pow_pos k
  have e := natDiv_add r Nat.one hs pos
  have step := natDiv_le_iff (m := p) (m' := (r.mul T).add (Nat.one.mul s)) hq
    (Arithmetic.mul_pos hs pos)
  have left : Eq (p.mul (s.mul T)) ((p.mul s).mul T) := (Nat.mul_assoc p s T).symm
  have right : Eq (((r.mul T).add (Nat.one.mul s)).mul q) (((r.mul q).mul T).add (q.mul s)) :=
    (Nat.add_mul (r.mul T) (Nat.one.mul s) q).trans
      ((congrArg (fun n : Nat => n.add ((Nat.one.mul s).mul q)) (Nat.mul_right_comm r T q)).trans
        (congrArg ((r.mul q).mul T).add ((congrArg (fun n : Nat => n.mul q) (Nat.one_mul s)).trans
          (Nat.mul_comm s q))))
  Iff.intro
    (fun h => Eq.subst (motive := fun n => Nat.le n _) left (Eq.subst (motive := Nat.le _) right
      (step.mp (FiniteRatio.le_congr (equivalent_refl _) e h))))
    (fun h => FiniteRatio.le_congr (equivalent_refl _) (equivalent_symm e) (step.mpr
      (Eq.subst (motive := fun n => Nat.le n _) left.symm
        (Eq.subst (motive := Nat.le _) right.symm h))))

/-- The interval between `x` and `y` has width at most `e > 0` exactly when neither exceeds the
other by more than `e`. -/
private theorem width_between_iff {x y e : FiniteRatio} (he : Lt zero e) :
    Iff (Le (RatioInterval.width ⟨FiniteRatio.min x y, FiniteRatio.max x y⟩).abs e)
      (And (Le x (y.add e)) (Le y (x.add e))) :=
  have pad : ∀ z : FiniteRatio, Le z (z.add e) := fun z => (FiniteRatio.lt_add_of_pos he z).left
  Iff.intro
    (fun h =>
      have small : Le (FiniteRatio.max x y) ((FiniteRatio.min x y).add e) :=
        FiniteRatio.sub_le_iff_le_add.mp
          (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) h)
      And.intro
        (FiniteRatio.le_trans (FiniteRatio.le_max_left x y) (FiniteRatio.le_trans small
          (FiniteRatio.add_le_add (FiniteRatio.min_le_right x y) (FiniteRatio.le_refl e))))
        (FiniteRatio.le_trans (FiniteRatio.le_max_right x y) (FiniteRatio.le_trans small
          (FiniteRatio.add_le_add (FiniteRatio.min_le_left x y) (FiniteRatio.le_refl e)))))
    (fun h =>
      have low : ∀ z, Le z (x.add e) → Le z (y.add e) →
          Le z ((FiniteRatio.min x y).add e) := fun z a b =>
        (FiniteRatio.min_cases x y).elim
          (fun g => Eq.subst (motive := fun m : FiniteRatio => Le z (m.add e)) g.left.symm a)
          (fun g => Eq.subst (motive := fun m : FiniteRatio => Le z (m.add e)) g.left.symm b)
      FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg
          (FiniteRatio.sub_nonneg_iff.mpr (FiniteRatio.min_le_max x y))))
        (FiniteRatio.sub_le_iff_le_add.mpr
          (FiniteRatio.max_le (low x (pad x) h.left) (low y h.right (pad y)))))

private def next (x : Convergent) : Convergent := nextFraction Nat.one.succ Nat.one Nat.one x

/-- The interval of `x` has width at most `2^-k`, cleared of denominators. -/
private def Narrow (k : Nat) (x : Convergent) : Prop :=
  let y := next x
  let T := Nat.one.succ.pow k
  let A := x.numerator.mul y.denominator
  let B := y.numerator.mul x.denominator
  let W := x.denominator.mul y.denominator
  And (Nat.le (A.mul T) ((B.mul T).add W)) (Nat.le (B.mul T) ((A.mul T).add W))

private theorem next_pos {x : Convergent} (hx : Nat.lt Nat.zero x.denominator) :
    Nat.lt Nat.zero (next x).denominator :=
  Eq.subst (motive := Nat.lt Nat.zero) (next_den x).symm
    (Nat.le_trans hx (Nat.le_add_left x.denominator x.numerator))

private theorem width_iff_narrow {x : Convergent} (hx : Nat.lt Nat.zero x.denominator) (k : Nat) :
    Iff (Le (betweenFractions Nat.one.succ Nat.one Nat.one x).width.abs (dyadic k))
      (Narrow k x) :=
  have hy := next_pos hx
  have swap := Nat.mul_comm (next x).denominator x.denominator
  (width_between_iff (FiniteRatio.dyadic_pos k)).trans (Iff.intro
    (fun h => And.intro ((le_add_dyadic_iff hx hy).mp h.left)
      (Eq.subst (motive := fun w => Nat.le _ (Nat.add _ w)) swap
        ((le_add_dyadic_iff hy hx).mp h.right)))
    (fun h => And.intro ((le_add_dyadic_iff hx hy).mpr h.left)
      ((le_add_dyadic_iff hy hx).mpr
        (Eq.subst (motive := fun w => Nat.le _ (Nat.add _ w)) swap.symm h.right))))

/-- One step halves the width. -/
private theorem narrow_next {k : Nat} {x : Convergent} (h : Narrow k x) : Narrow k.succ (next x) :=
  let y := next x
  let q := x.denominator
  let s := y.denominator
  let u := (next y).denominator
  have hs : Eq s (x.numerator.add q) := next_den x
  have hr : Eq y.numerator (s.add q) :=
    (next_num x).trans (congrArg (fun n : Nat => n.add q) hs.symm)
  have hu : Eq u (y.numerator.add s) := next_den y
  have ht : Eq (next y).numerator (u.add s) :=
    (next_num y).trans (congrArg (fun n : Nat => n.add s) hu.symm)
  have e := determinant hs hr hu ht
  have small : Nat.le (q.add q) u :=
    Eq.subst (motive := Nat.le _) (weights hs hr hu ht).right.symm
      (Nat.le_trans (Nat.add_le_add
        (Eq.subst (motive := Nat.le q) hs.symm (Nat.le_add_left q x.numerator))
        (Eq.subst (motive := Nat.le q) hs.symm (Nat.le_add_left q x.numerator)))
        (Nat.le_add_right _ _))
  have grow : Nat.le ((q.mul s).add (q.mul s)) (s.mul u) :=
    Eq.subst (motive := fun n => Nat.le n (s.mul u))
      ((Nat.mul_comm s (q.add q)).trans (Nat.add_mul q q s)) (Nat.mul_le_mul_left s small)
  And.intro (doubled e h.right grow) (doubled e.symm h.left grow)

/-- The next interval lies inside the present one, for every start with a positive denominator. -/
private theorem inside_next {x : Convergent} (hx : Nat.lt Nat.zero x.denominator) :
    RatioInterval.Inside (betweenFractions Nat.one.succ Nat.one Nat.one (next x))
      (betweenFractions Nat.one.succ Nat.one Nat.one x) :=
  let y := next x
  let z := next y
  let val := fun w : Convergent => natDiv w.numerator w.denominator
  have hy := next_pos hx
  have hz := next_pos hy
  have hs : Eq y.denominator (x.numerator.add x.denominator) := next_den x
  have hr : Eq y.numerator (y.denominator.add x.denominator) :=
    (next_num x).trans (congrArg (fun n : Nat => n.add x.denominator) hs.symm)
  have hu : Eq z.denominator (y.numerator.add y.denominator) := next_den y
  have ht : Eq z.numerator (z.denominator.add y.denominator) :=
    (next_num y).trans (congrArg (fun n : Nat => n.add y.denominator) hu.symm)
  have between : And (Le (FiniteRatio.min (val x) (val y)) (val z))
      (Le (val z) (FiniteRatio.max (val x) (val y))) :=
    (FiniteRatio.lt_or_le (val y) (val x)).elim
      (fun l =>
        have m := mediant_down hs hr hu ht ((natDiv_le_iff hy hx).mp l.left)
        And.intro (FiniteRatio.le_trans (FiniteRatio.min_le_right _ _)
            ((natDiv_le_iff hy hz).mpr m.right))
          (FiniteRatio.le_trans ((natDiv_le_iff hz hx).mpr m.left) (FiniteRatio.le_max_left _ _)))
      (fun l =>
        have m := mediant_up hs hr hu ht ((natDiv_le_iff hx hy).mp l)
        And.intro (FiniteRatio.le_trans (FiniteRatio.min_le_left _ _)
            ((natDiv_le_iff hx hz).mpr m.left))
          (FiniteRatio.le_trans ((natDiv_le_iff hz hy).mpr m.right)
            (FiniteRatio.le_max_right _ _)))
  And.intro (FiniteRatio.le_min (FiniteRatio.min_le_right _ _) between.left)
    (FiniteRatio.max_le (FiniteRatio.le_max_right _ _) between.right)

private theorem narrow_zero_iff (p q : Nat) : Iff (Narrow Nat.zero ⟨p, q⟩)
    (And (Nat.le (p.mul p) ((Nat.one.succ.mul (q.mul q)).add (q.mul (p.add q))))
      (Nat.le (Nat.one.succ.mul (q.mul q)) ((p.mul p).add (q.mul (p.add q))))) :=
  let x : Convergent := ⟨p, q⟩
  let y := next x
  let m := p.mul q
  let W := q.mul (p.add q)
  have hs : Eq y.denominator (p.add q) := next_den x
  have hA : Eq ((p.mul y.denominator).mul Nat.one) ((p.mul p).add m) :=
    (Nat.mul_one _).trans ((congrArg p.mul hs).trans (Nat.mul_add p p q))
  have hB : Eq ((y.numerator.mul q).mul Nat.one) ((Nat.one.succ.mul (q.mul q)).add m) :=
    (Nat.mul_one _).trans ((congrArg (fun n : Nat => n.mul q) (next_num x)).trans
      ((Nat.add_mul (p.add q) q q).trans ((congrArg (fun n : Nat => n.add (q.mul q))
        (Nat.add_mul p q q)).trans ((Nat.add_assoc m (q.mul q) (q.mul q)).trans
          ((Nat.add_comm m _).trans (congrArg (fun n : Nat => n.add m)
            (Nat.two_mul (q.mul q)).symm))))))
  have hW : Eq (q.mul y.denominator) W := congrArg q.mul hs
  have cancel : ∀ {a b a' b' w : Nat}, Eq a' (a.add m) → Eq b' (b.add m) → Eq w W →
      Iff (Nat.le a' (b'.add w)) (Nat.le a (b.add W)) := fun {_ b a' b' w} ea eb ew =>
    have right : Eq (b'.add w) ((b.add W).add m) :=
      (congrArg (fun n : Nat => n.add w) eb).trans ((congrArg (b.add m).add ew).trans
        (Nat.add_right_comm b m W))
    Iff.intro
      (fun h => Nat.le_of_add_le_add_right (Eq.subst (motive := fun n => Nat.le n _) ea
        (Eq.subst (motive := Nat.le a') right h)))
      (fun h => Eq.subst (motive := fun n => Nat.le n (b'.add w)) ea.symm
        (Eq.subst (motive := Nat.le _) right.symm (Nat.add_le_add_right h m)))
  Iff.intro
    (fun h => And.intro ((cancel hA hB hW).mp h.left) ((cancel hB hA hW).mp h.right))
    (fun h => And.intro ((cancel hA hB hW).mpr h.left) ((cancel hB hA hW).mpr h.right))

/-! ### The starts of the Pell machine -/

/-- **Which starts work.** For `q > 0` the Pell machine started in `p / q` is ordered, nested and at
most `2^-k` wide at every step `k` exactly when `|p² - 2 q²| ≤ q (p + q)`, that is, when its first
interval has width at most one. The absolute value is written as two inequalities. -/
theorem isDyadic_pell_iff {p q : Nat} (hq : Nat.lt Nat.zero q) :
    Iff (IsDyadic (pell ⟨p, q⟩))
      (And (Nat.le (p.mul p) ((Nat.one.succ.mul (q.mul q)).add (q.mul (p.add q))))
        (Nat.le (Nat.one.succ.mul (q.mul q)) ((p.mul p).add (q.mul (p.add q))))) :=
  let M := pell ⟨p, q⟩
  Iff.intro
    (fun h => (narrow_zero_iff p q).mp ((width_iff_narrow (x := ⟨p, q⟩) hq Nat.zero).mp
      ((isDyadic_iff_orbit M).mp h Nat.zero ⟨p, q⟩ rfl).left.right))
    (fun h =>
      have run : ∀ k, Exists (fun x => And (Eq (M.state k) (Option.some x))
          (And (Nat.lt Nat.zero x.denominator) (Narrow k x))) := fun k =>
        Nat.rec (motive := fun k => Exists (fun x => And (Eq (M.state k) (Option.some x))
            (And (Nat.lt Nat.zero x.denominator) (Narrow k x))))
          (Exists.intro ⟨p, q⟩ (And.intro rfl (And.intro hq ((narrow_zero_iff p q).mpr h))))
          (fun _ ih => ih.elim (fun x hx => Exists.intro (next x)
            (And.intro (congrArg M.advance hx.left)
              (And.intro (next_pos hx.right.left) (narrow_next hx.right.right))))) k
      (isDyadic_iff_orbit M).mpr (fun k y hy => (run k).elim (fun _ hx =>
        have facts : And (Nat.lt Nat.zero y.denominator) (Narrow k y) :=
          Eq.subst (motive := fun x : Convergent => And (Nat.lt Nat.zero x.denominator)
            (Narrow k x)) (Option.some.inj (hx.left.symm.trans hy)) hx.right
        And.intro (And.intro (FiniteRatio.min_le_max _ _)
            ((width_iff_narrow facts.left k).mpr facts.right))
          (Exists.intro (next y) (And.intro rfl (inside_next facts.left))))))

/-- **The Pell machine.** From the start `1 / 1` its intervals `[1, 3/2], [7/5, 3/2], …` are
ordered, nested and at most `2^-k` wide at step `k`. -/
theorem isDyadic_pell : IsDyadic (pell ⟨Nat.one, Nat.one⟩) :=
  (isDyadic_pell_iff Nat.zero_lt_one).mpr (And.intro
    (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_succ Nat.one.succ))

/-- **Not every start works.** With the same step and a start `1 / m`, `m ≥ 2`, the first interval
from `1 / m` to `(1 + 2 m) / (1 + m)` is already wider than one. -/
theorem not_isDyadic_pell {m : Nat} (hm : Nat.le Nat.one.succ m) :
    Not (IsDyadic (pell ⟨Nat.one, m⟩)) := fun h =>
  have pos : Nat.lt Nat.zero m := Nat.le_trans (Nat.zero_lt_succ _) hm
  have bound := ((isDyadic_pell_iff pos).mp h).right
  have square : Nat.lt m.succ (m.mul m) := Nat.le_trans (Nat.add_le_add_left hm m)
    (Eq.subst (motive := fun x => Nat.le x (m.mul m)) (Nat.two_mul m) (Nat.mul_le_mul_right m hm))
  have total : Eq (Nat.one.add (m.mul (Nat.one.add m))) (m.succ.add (m.mul m)) :=
    (congrArg Nat.one.add ((Nat.mul_add m Nat.one m).trans
      (congrArg (fun n : Nat => n.add (m.mul m)) (Nat.mul_one m)))).trans
      ((Nat.add_assoc Nat.one m (m.mul m)).symm.trans
        (congrArg (fun n : Nat => n.add (m.mul m)) (Nat.add_comm Nat.one m)))
  Nat.not_le_of_lt square (Nat.le_of_add_le_add_right
    (Eq.subst (motive := fun n => Nat.le n _) (Nat.two_mul (m.mul m))
      (Eq.subst (motive := Nat.le _) total bound)))

end Omega.IntervalMachine

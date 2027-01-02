/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Nonnegative
public import OmegaMath.Calculus.Functions.PowerSeries
public import OmegaMath.Calculus.Integral.Stream.Operations

/-!
Omega original.

The square root on every rational interval of nonnegative numbers, as a stream extension. Binary
digits are found one after the other by comparing squares: a digit is kept when the square of the
new approximation does not exceed the argument. On `[l, u]` the lower end is the approximation from
below for `l`, the upper end is the one for `u` plus the current step.

The square of the value at an interval contains the interval, and the value is the only nonnegative
number with this property.
-/

noncomputable section

@[expose] public section

namespace Omega.SquareRoot

open Omega.Polynomial (Variables prove e0 e1 e2)
open FiniteRatio (Le Lt Equivalent zero one twoPow dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Same Inside Ordered Overlap point)
open Integral (IntervalMap StreamExtension)

/-! ### Squares of nonnegative numbers -/

/-- For `a ≥ 0` the inequality `b² ≤ a²` gives `b ≤ a`. -/
theorem le_of_square_le {a b : FiniteRatio} (ha : Le zero a) (h : Le (b.mul b) (a.mul a)) :
    Le b a :=
  (FiniteRatio.lt_or_le a b).elim (fun s =>
    have pos : Lt zero b := FiniteRatio.lt_of_le_of_lt ha s
    False.elim (FiniteRatio.lt_iff_not_le.mp (FiniteRatio.mul_lt_mul_of_pos_left pos s)
      (FiniteRatio.le_trans h (FiniteRatio.mul_le_mul_of_nonneg_right ha s.left)))) (fun s => s)

/-- For `0 ≤ a ≤ b` the squares satisfy `a² ≤ b²`. -/
theorem square_le_square {a b : FiniteRatio} (ha : Le zero a) (h : Le a b) :
    Le (a.mul a) (b.mul b) :=
  FiniteRatio.mul_le_mul h h ha (FiniteRatio.le_trans ha h)

/-! ### Digits -/

/-- The step number `k`, `2 ^ s / 2 ^ k`. -/
def step (s : Nat) (k : Nat) : FiniteRatio :=
  Nat.rec (motive := fun _ => FiniteRatio) (twoPow s) (fun _ d => d.half) k

/-- Every step is positive. -/
theorem step_pos (s k : Nat) : Lt zero (step s k) :=
  Nat.rec (motive := fun k => Lt zero (step s k)) (FiniteRatio.twoPow_pos s)
    (fun _ ih => FiniteRatio.half_pos ih) k

/-- The step number `k` is `2 ^ s 2 ^ -k`. -/
theorem step_eq (s k : Nat) : Equivalent (step s k) ((twoPow s).mul (dyadic k)) :=
  Nat.rec (motive := fun k => Equivalent (step s k) ((twoPow s).mul (dyadic k)))
    (equivalent_symm (rationalRingLaws.mul_one (twoPow s)))
    (fun k ih =>
      let d := dyadic k.succ
      let h : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩
      have two : Equivalent (d.add d) (dyadic k) := FiniteRatio.dyadic_add_self k
      have whole : Equivalent (h.add h) one :=
        equivalent_trans (FiniteRatio.add_congr (equivalent_symm (FiniteRatio.one_mul h))
          (equivalent_symm (FiniteRatio.one_mul h))) (FiniteRatio.half_add_half one)
      equivalent_trans (FiniteRatio.half_congr ih)
        (equivalent_trans (FiniteRatio.mul_congr (FiniteRatio.mul_congr (equivalent_refl _)
            (equivalent_symm two)) (equivalent_refl h))
          (equivalent_trans (prove rationalRing rationalRingLaws
              (.cons (twoPow s) (.cons d (.cons h (Variables.nil rationalRing))))
              (.mul (.mul e0 (.add e1 e1)) e2) (.mul (.mul e0 e1) (.add e2 e2)) rfl)
            (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) whole)
              (rationalRingLaws.mul_one _))))) k

/-- The next approximation of the square root of `t` from below: `a + d` if `(a + d)² ≤ t`, and `a`
otherwise. -/
def next (t a d : FiniteRatio) : FiniteRatio :=
  FiniteRatio.bySign (t.sub ((a.add d).mul (a.add d))).num (a.add d) a

/-- The approximation number `k` of the square root of `t` from below, in multiples of the step
number `k`. -/
def floor (s : Nat) (t : FiniteRatio) (k : Nat) : FiniteRatio :=
  Nat.rec (motive := fun _ => FiniteRatio) zero (fun k a => next t a (step s k.succ)) k

/-- The next approximation is the larger number when its square is at most `t`, and the old one when
the square is larger. -/
theorem next_cases (t a d : FiniteRatio) :
    Or (And (Le ((a.add d).mul (a.add d)) t) (Eq (next t a d) (a.add d)))
      (And (Not (Le ((a.add d).mul (a.add d)) t)) (Eq (next t a d) a)) :=
  let b := a.add d
  have test : Iff (Le (b.mul b) t) (Int.NonNeg (t.sub (b.mul b)).num) :=
    (FiniteRatio.sub_nonneg_iff.symm).trans FiniteRatio.zero_le_iff_num_nonneg
  Int.rec (motive := fun z => Iff (Le (b.mul b) t) (Int.NonNeg z) →
      Or (And (Le (b.mul b) t) (Eq (FiniteRatio.bySign z b a) b))
        (And (Not (Le (b.mul b) t)) (Eq (FiniteRatio.bySign z b a) a)))
    (fun n e => Or.inl (And.intro (e.mpr (Int.NonNeg.mk n)) rfl))
    (fun n e => Or.inr (And.intro (fun h => Int.not_nonneg_negSucc n (e.mp h)) rfl))
    (t.sub (b.mul b)).num test

/-- The approximations are nonnegative and rise. -/
theorem floor_rises (s : Nat) (t : FiniteRatio) (k : Nat) :
    And (Le zero (floor s t k)) (Le (floor s t k) (floor s t k.succ)) :=
  have up (k : Nat) : Le (floor s t k) (floor s t k.succ) :=
    (next_cases t (floor s t k) (step s k.succ)).elim
      (fun h => Eq.subst (motive := Le (floor s t k)) h.right.symm
        (FiniteRatio.le_of_lt (FiniteRatio.lt_add_of_pos (step_pos s k.succ) _)))
      (fun h => Eq.subst (motive := Le (floor s t k)) h.right.symm (FiniteRatio.le_refl _))
  And.intro (Nat.rec (motive := fun k => Le zero (floor s t k)) (FiniteRatio.le_refl zero)
    (fun k ih => FiniteRatio.le_trans ih (up k)) k) (up k)

/-- The approximation plus the step is nonnegative. -/
theorem ceiling_nonneg (s : Nat) (t : FiniteRatio) (k : Nat) :
    Le zero ((floor s t k).add (step s k)) :=
  FiniteRatio.le_trans (floor_rises s t k).left
    (FiniteRatio.le_of_lt (FiniteRatio.lt_add_of_pos (step_pos s k) _))

/-- The approximation plus the step falls. -/
theorem ceiling_falls (s : Nat) (t : FiniteRatio) (k : Nat) :
    Le ((floor s t k.succ).add (step s k.succ)) ((floor s t k).add (step s k)) :=
  let a := floor s t k
  let d := step s k.succ
  have halves : Equivalent ((a.add d).add d) (a.add (step s k)) :=
    equivalent_trans (rationalRingLaws.add_assoc a d d)
      (FiniteRatio.add_congr (equivalent_refl a) (FiniteRatio.half_add_half (step s k)))
  (next_cases t a d).elim
    (fun h => Eq.subst (motive := fun b => Le (b.add d) (a.add (step s k))) h.right.symm
      (FiniteRatio.le_of_equivalent halves))
    (fun h => Eq.subst (motive := fun b => Le (b.add d) (a.add (step s k))) h.right.symm
      (FiniteRatio.le_trans (FiniteRatio.le_of_lt (FiniteRatio.lt_add_of_pos (step_pos s k.succ) _))
        (FiniteRatio.le_of_equivalent halves)))

/-- For `0 ≤ t ≤ 2 ^ s` the square of every approximation is at most `t`, and the square of the
approximation plus the step is at least `t`. -/
theorem floor_bounds {s : Nat} {t : FiniteRatio} (h : Le zero t) (g : Le t (twoPow s)) (k : Nat) :
    And (Le ((floor s t k).mul (floor s t k)) t)
      (Le t (((floor s t k).add (step s k)).mul ((floor s t k).add (step s k)))) :=
  Nat.rec (motive := fun k => And (Le ((floor s t k).mul (floor s t k)) t)
      (Le t (((floor s t k).add (step s k)).mul ((floor s t k).add (step s k)))))
    (And.intro (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.zero_mul zero)) h)
      (have one_le : Le one (twoPow s) := (FiniteRatio.natDiv_le_iff Nat.zero_lt_one
          Nat.zero_lt_one).mpr (Nat.mul_le_mul_right Nat.one (Nat.two_pow_pos s))
        have self : Le (twoPow s) ((twoPow s).mul (twoPow s)) :=
          FiniteRatio.le_congr (FiniteRatio.one_mul _) (equivalent_refl _)
            (FiniteRatio.mul_le_mul_of_nonneg_right
              (FiniteRatio.le_of_lt (FiniteRatio.twoPow_pos s)) one_le)
        have e : Equivalent (twoPow s) (zero.add (twoPow s)) :=
          equivalent_symm (rationalRingLaws.zero_add _)
        FiniteRatio.le_trans g (FiniteRatio.le_trans self
          (FiniteRatio.le_of_equivalent (FiniteRatio.mul_congr e e)))))
    (fun k ih =>
      let a := floor s t k
      let d := step s k.succ
      have halves : Equivalent (a.add (step s k)) ((a.add d).add d) :=
        equivalent_symm (equivalent_trans (rationalRingLaws.add_assoc a d d)
          (FiniteRatio.add_congr (equivalent_refl a) (FiniteRatio.half_add_half (step s k))))
      (next_cases t a d).elim
        (fun c => Eq.subst (motive := fun b => And (Le (b.mul b) t)
            (Le t ((b.add d).mul (b.add d)))) c.right.symm
          (And.intro c.left (FiniteRatio.le_trans ih.right
            (FiniteRatio.le_of_equivalent (FiniteRatio.mul_congr halves halves)))))
        (fun c => Eq.subst (motive := fun b => And (Le (b.mul b) t)
            (Le t ((b.add d).mul (b.add d)))) c.right.symm
          (And.intro ih.left (FiniteRatio.le_of_not_le c.left)))) k

/-- A larger number has approximations that are at least as large. -/
theorem floor_mono (s : Nat) {t t' : FiniteRatio} (h : Le t t') (k : Nat) :
    Le (floor s t k) (floor s t' k) :=
  have both : Or (Eq (floor s t k) (floor s t' k))
      (Le ((floor s t k).add (step s k)) (floor s t' k)) :=
    Nat.rec (motive := fun k => Or (Eq (floor s t k) (floor s t' k))
        (Le ((floor s t k).add (step s k)) (floor s t' k)))
      (Or.inl rfl)
      (fun k ih =>
        let a := floor s t k
        let d := step s k.succ
        ih.elim
          (fun e => (next_cases t a d).elim
            (fun c => (next_cases t' a d).elim
              (fun c' => Or.inl (c.right.trans (c'.right.symm.trans
                (congrArg (fun b => next t' b d) e))))
              (fun c' => False.elim (c'.left (FiniteRatio.le_trans c.left h))))
            (fun c => (next_cases t' a d).elim
              (fun c' => Or.inr (Eq.subst (motive := fun b => Le (b.add d) (floor s t' k.succ))
                c.right.symm (FiniteRatio.ge_of_equivalent (RatioPolynomial.ratiosLaws.of_eq
                  ((congrArg (fun b => next t' b d) e.symm).trans c'.right)))))
              (fun c' => Or.inl (c.right.trans (c'.right.symm.trans
                (congrArg (fun b => next t' b d) e))))))
          (fun l => Or.inr (FiniteRatio.le_trans (ceiling_falls s t k)
            (FiniteRatio.le_trans l (floor_rises s t' k).right)))) k
  both.elim (fun e => FiniteRatio.le_of_equivalent (RatioPolynomial.ratiosLaws.of_eq e))
    (fun l => FiniteRatio.le_trans
      (FiniteRatio.le_of_lt (FiniteRatio.lt_add_of_pos (step_pos s k) _)) l)

/-! ### Enclosures -/

/-- The interval of order `k` for the square roots of the numbers in `I`. -/
def enclosure (s : Nat) (I : RatioInterval) (k : Nat) : RatioInterval :=
  ⟨floor s I.lower k, (floor s I.upper k).add (step s k)⟩

/-- If `p² ≤ u`, `l ≤ q²`, `u - l ≤ η²` and `q, η ≥ 0`, then `p ≤ q + η`. -/
theorem le_add_of_squares {p q l u η : FiniteRatio} (hq : Le zero q) (hη : Le zero η)
    (hp : Le (p.mul p) u) (hl : Le l (q.mul q)) (w : Le (u.sub l) (η.mul η)) : Le p (q.add η) :=
  have sum : Le zero (q.add η) := FiniteRatio.le_congr (rationalRingLaws.add_zero zero)
    (equivalent_refl _) (FiniteRatio.add_le_add hq hη)
  le_of_square_le sum (FiniteRatio.le_trans hp
    (FiniteRatio.le_trans (FiniteRatio.sub_le_iff_le_add.mp w)
      (FiniteRatio.le_trans (FiniteRatio.add_le_add_right hl (η.mul η))
        (FiniteRatio.le_congr (rationalRingLaws.add_zero _)
          (prove rationalRing rationalRingLaws (.cons q (.cons η (Variables.nil rationalRing)))
            (.add (.add (.mul e0 e0) (.mul e1 e1)) (.add (.mul e0 e1) (.mul e0 e1)))
            (.mul (.add e0 e1) (.add e0 e1)) rfl)
          (FiniteRatio.add_le_add_left (FiniteRatio.le_congr (rationalRingLaws.add_zero zero)
            (equivalent_refl _) (FiniteRatio.add_le_add (FiniteRatio.mul_nonneg hq hη)
              (FiniteRatio.mul_nonneg hq hη))) _)))))

/-- If `I` lies in `[0, 2 ^ s]` and has width at most `η²`, its enclosure of order `k` has width at
most `η` plus two steps. -/
theorem width_enclosure_le {s : Nat} {I : RatioInterval} (o : Ordered I) (h : Le zero I.lower)
    (g : Le I.upper (twoPow s)) {η : FiniteRatio} (hη : Le zero η)
    (w : Le I.width (η.mul η)) (k : Nat) :
    Le (enclosure s I k).width (η.add ((step s k).add (step s k))) :=
  let a := floor s I.lower k
  let b := floor s I.upper k
  let d := step s k
  have close : Le b ((a.add d).add η) := le_add_of_squares (ceiling_nonneg s _ k) hη
    (floor_bounds (FiniteRatio.le_trans h o) g k).left
    (floor_bounds h (FiniteRatio.le_trans o g) k).right w
  FiniteRatio.sub_le_iff_le_add.mpr (FiniteRatio.le_trans (FiniteRatio.add_le_add_right close d)
    (FiniteRatio.le_of_equivalent (prove rationalRing rationalRingLaws
      (.cons a (.cons d (.cons η (Variables.nil rationalRing))))
      (.add (.add (.add e0 e1) e2) e1) (.add e0 (.add e2 (.add e1 e1))) rfl)))

/-! ### The stream extension -/

/-- The enclosures of order `k` as a monotone interval map. -/
def enclosureMap (s : Nat) (D : RatioInterval) (k : Nat) : IntervalMap D where
  toFun I := enclosure s I k
  ordered _ o _ := FiniteRatio.le_trans (floor_mono s o k)
    (FiniteRatio.le_of_lt (FiniteRatio.lt_add_of_pos (step_pos s k) _))
  inside _ _ _ g _ := And.intro (floor_mono s g.left k)
    (FiniteRatio.add_le_add_right (floor_mono s g.right k) _)

/-- The square root on an interval `D` of nonnegative rational numbers as a stream extension. An
interval of width at most `(ε / 2)²` has a value of width at most `ε` from the order on at which the
step is at most `ε / 4`. -/
def sqrt (D : RatioInterval) (h : Le zero D.lower) : StreamExtension D :=
  let s := FiniteRatio.ceilLog2 D.upper
  { map := enclosureMap s D
    nested := fun n I _ _ => And.intro (floor_rises s I.lower n).right (ceiling_falls s I.upper n)
    precision := fun ε => ε.half.mul ε.half
    precision_pos := fun _ hε => FiniteRatio.mul_pos (FiniteRatio.half_pos hε)
      (FiniteRatio.half_pos hε)
    stage := fun ε => FiniteRatio.ceilLog2 ((twoPow s).mul ε.half.half.inv)
    narrow := fun ε _ n hε o i w l =>
      have hh := FiniteRatio.half_pos hε
      have small : Le (step s n) ε.half.half :=
        FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (step_eq s n))
          (FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_left
              (FiniteRatio.le_of_lt (FiniteRatio.twoPow_pos s))
              (FiniteRatio.dyadic_le_iff.mpr l))
            (FiniteRatio.mul_dyadic_ceilLog2_le (twoPow s) (FiniteRatio.half_pos hh)))
      FiniteRatio.le_trans
        (width_enclosure_le o (FiniteRatio.le_trans h i.left)
          (FiniteRatio.le_trans i.right (FiniteRatio.le_twoPow_ceilLog2 D.upper))
          (FiniteRatio.le_of_lt hh) w n)
        (FiniteRatio.le_trans (FiniteRatio.add_le_add_left
            (FiniteRatio.le_trans (FiniteRatio.add_le_add small small)
              (FiniteRatio.le_of_equivalent (FiniteRatio.half_add_half ε.half))) ε.half)
          (FiniteRatio.le_of_equivalent (FiniteRatio.half_add_half ε))) }

/-! ### The value and its square -/

section Value

variable {D : RatioInterval} (h : Le zero D.lower)

/-- On an interval `I` inside `D` the lower end of the value is nonnegative with square at most the
lower end of `I`, and the square of the upper end is at least the upper end of `I`. -/
theorem sqrt_bounds {I : RatioInterval} (o : Ordered I) (i : Inside I D) (n : Nat) :
    let V := ((sqrt D h).map n).toFun I
    And (Le zero V.lower) (And (Le (V.lower.mul V.lower) I.lower)
      (Le I.upper (V.upper.mul V.upper))) :=
  let s := FiniteRatio.ceilLog2 D.upper
  have top : Le I.upper (twoPow s) :=
    FiniteRatio.le_trans i.right (FiniteRatio.le_twoPow_ceilLog2 D.upper)
  have low : Le zero I.lower := FiniteRatio.le_trans h i.left
  And.intro (floor_rises s I.lower n).left
    (And.intro (floor_bounds low (FiniteRatio.le_trans o top) n).left
      (floor_bounds (FiniteRatio.le_trans low o) top n).right)

/-- The square of the value at an interval `I` contains `I`, at every level. In particular the
square of the value at a rational point contains the point. -/
theorem inside_sqrt_mul_self {I : RatioInterval} (o : Ordered I) (i : Inside I D) (n : Nat) :
    Inside I ((((sqrt D h).map n).toFun I).mul (((sqrt D h).map n).toFun I)) :=
  let V := ((sqrt D h).map n).toFun I
  have oV : Ordered V := ((sqrt D h).map n).ordered I o i
  have b := sqrt_bounds h o i n
  have same := RatioInterval.mul_same_of_nonneg b.left b.left oV oV
  RatioInterval.inside_congr (RatioInterval.same_refl I) (RatioInterval.same_symm same)
    (And.intro b.right.left b.right.right)

/-- The square of the value at a rational point is a convergent sequence. -/
theorem convergent_sqrt_mul_self {x : FiniteRatio} (hx : Inside (point x) D) :
    RatioInterval.Sequence.Convergent (RatioInterval.Sequence.mul ((sqrt D h).value x)
      ((sqrt D h).value x)) :=
  ((sqrt D h).convergent_value hx).mul ((sqrt D h).convergent_value hx)

/-- An interval of nonnegative numbers whose square overlaps `I` overlaps the value at `I`, at every
level. -/
theorem overlap_of_square {I J : RatioInterval} (o : Ordered I) (i : Inside I D) (oJ : Ordered J)
    (pJ : Le zero J.lower) (g : Overlap (J.mul J) I) (n : Nat) :
    Overlap J (((sqrt D h).map n).toFun I) :=
  have b := sqrt_bounds h o i n
  have r := RatioInterval.overlap_congr (RatioInterval.mul_same_of_nonneg pJ pJ oJ oJ)
    (RatioInterval.same_refl I) g
  And.intro
    (le_of_square_le (FiniteRatio.le_trans b.left (((sqrt D h).map n).ordered I o i))
      (FiniteRatio.le_trans r.left b.right.right))
    (le_of_square_le (FiniteRatio.le_trans pJ oJ) (FiniteRatio.le_trans b.right.left r.right))

/-- The values at overlapping intervals overlap at all pairs of levels, whatever the two domains
are. In particular the value at a rational point does not depend on the domain. -/
theorem overlap_sqrt {E : RatioInterval} (k : Le zero E.lower) {I J : RatioInterval}
    (oI : Ordered I) (oJ : Ordered J) (i : Inside I D) (j : Inside J E) (g : Overlap I J)
    (n m : Nat) :
    Overlap (((sqrt D h).map n).toFun I) (((sqrt E k).map m).toFun J) :=
  overlap_of_square k oJ j (((sqrt D h).map n).ordered I oI i) (sqrt_bounds h oI i n).left
    (RatioInterval.Sequence.overlap_mono g (inside_sqrt_mul_self h oI i n)
      (RatioInterval.inside_refl J)) m

omit h in
/-- If `p² ≤ t`, the square of `J` reaches `t`, the upper end of `J` is nonnegative and `J` is
narrower than `p`, then the upper end of `J` is at least `p`. -/
private theorem le_upper_of_narrow {J : RatioInterval} {p t : FiniteRatio} (oJ : Ordered J)
    (uJ : Le zero J.upper) (sq : Le (p.mul p) t) (w : Lt J.width p)
    (g : Le t (J.mul J).upper) : Le p J.upper :=
  (FiniteRatio.lt_or_le J.upper p).elim (fun s =>
    let m := J.magnitude
    have pos : Lt zero p := FiniteRatio.lt_of_le_of_lt uJ s
    have low : Lt J.lower.neg p := FiniteRatio.lt_of_le_of_lt
      (FiniteRatio.le_congr (rationalRingLaws.zero_add _) (equivalent_refl _)
        (FiniteRatio.add_le_add_right uJ J.lower.neg)) w
    have small : Lt m p := FiniteRatio.max_elim (fun z => Lt z p)
      (FiniteRatio.max_elim (fun z => Lt z p) (FiniteRatio.lt_of_le_of_lt oJ s) low)
      (FiniteRatio.max_elim (fun z => Lt z p) s
        (FiniteRatio.lt_of_le_of_lt (FiniteRatio.neg_le_neg oJ) low))
    have top : Le (J.mul J).upper (p.mul m) :=
      FiniteRatio.le_trans (FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
          (FiniteRatio.le_max_right _ _))
        (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (RatioInterval.magnitude_mul J J))
          (FiniteRatio.mul_le_mul_of_nonneg_right (RatioInterval.magnitude_nonneg J) small.left))
    False.elim (FiniteRatio.lt_iff_not_le.mp (FiniteRatio.mul_lt_mul_of_pos_left pos small)
      (FiniteRatio.le_trans sq (FiniteRatio.le_trans g top)))) (fun l => l)

/-- The square root is determined by its square and its sign: a convergent interval sequence `J`
overlaps the value at the argument `x` exactly when its square overlaps `x` and no interval of `J`
lies entirely below zero. The argument is any convergent interval sequence inside `D`. -/
theorem overlap_sqrt_iff {x J : Nat → RatioInterval} (c : RatioInterval.Sequence.Convergent x)
    (hx : ∀ n, Inside (x n) D) (cJ : RatioInterval.Sequence.Convergent J) :
    Iff (RatioInterval.Sequence.Overlap J ((sqrt D h).along x))
      (And (RatioInterval.Sequence.Overlap (RatioInterval.Sequence.mul J J) x)
        (∀ n, Le zero (J n).upper)) :=
  have bounds (n : Nat) := sqrt_bounds h (c.ordered n) (hx n) n
  Iff.intro
    (fun g => And.intro
      (RatioInterval.Sequence.overlap_trans_of_convergent
        (fun k m l => RatioInterval.mul_inside (cJ.ordered m) (cJ.ordered m) (cJ.nested k m l)
          (cJ.nested k m l))
        (((sqrt D h).mul (sqrt D h)).convergent_along c hx) c.nested
        (fun n => RatioInterval.overlap_mul (g n) (g n))
        (fun n => RatioInterval.overlap_symm (RatioInterval.overlap_of_inside (c.ordered n)
          (RatioInterval.inside_refl _) (inside_sqrt_mul_self h (c.ordered n) (hx n) n))))
      (fun n => FiniteRatio.le_trans (bounds n).left (g n).right))
    (fun g n =>
      let V := (sqrt D h).along x n
      have vU : Le zero V.upper := FiniteRatio.le_trans (bounds n).left
        (((sqrt D h).map n).ordered _ (c.ordered n) (hx n))
      (FiniteRatio.le_total zero (J n).lower).elim
        (fun pos => overlap_of_square h (c.ordered n) (hx n) (cJ.ordered n) pos (g.left n) n)
        (fun neg => And.intro (FiniteRatio.le_trans neg vU)
          ((FiniteRatio.lt_or_le zero V.lower).elim
            (fun pos => (cJ.beyond pos n).elim (fun m hm =>
              FiniteRatio.le_trans (le_upper_of_narrow (cJ.ordered m) (g.right m)
                  (bounds n).right.left hm.right (FiniteRatio.le_trans
                    (c.nested n m hm.left).left (g.left m).right))
                (cJ.nested n m hm.left).right))
            (fun low => FiniteRatio.le_trans low (g.right n)))))

/-- `√(x²) = |x|`: every level of the value at `x²` contains `|x|`, for rational `x`. -/
theorem abs_mem_sqrt_mul_self {x : FiniteRatio} (hx : Inside (point (x.mul x)) D) (n : Nat) :
    Mem x.abs ((sqrt D h).value (x.mul x) n) :=
  have b := sqrt_bounds h (RatioInterval.ordered_point _) hx n
  have o := ((sqrt D h).map n).ordered _ (RatioInterval.ordered_point (x.mul x)) hx
  have self : Equivalent (x.abs.mul x.abs) (x.mul x) :=
    (FiniteRatio.le_total zero x).elim
      (fun g => FiniteRatio.mul_congr (FiniteRatio.abs_of_nonneg g) (FiniteRatio.abs_of_nonneg g))
      (fun g => equivalent_trans
        (FiniteRatio.mul_congr (FiniteRatio.abs_of_nonpos g) (FiniteRatio.abs_of_nonpos g))
        (prove rationalRing rationalRingLaws (.cons x (Variables.nil rationalRing))
          (.mul (.neg e0) (.neg e0)) (.mul e0 e0) rfl))
  (RatioInterval.mem_iff_of_ordered o).mpr (And.intro
    (le_of_square_le (FiniteRatio.abs_nonneg x)
      (FiniteRatio.le_trans b.right.left (FiniteRatio.ge_of_equivalent self)))
    (le_of_square_le (FiniteRatio.le_trans b.left o)
      (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent self) b.right.right)))

/-- `√(x y) = √x √y` on intervals: if `K` overlaps the product of `I` and `J`, the value at `K`
overlaps the product of the values at `I` and `J` at all levels, whatever the three domains are.
With intervals of width zero this is the identity at rational numbers. -/
theorem sqrt_mul {A B : RatioInterval} (hA : Le zero A.lower) (hB : Le zero B.lower)
    {I J K : RatioInterval} (oI : Ordered I) (oJ : Ordered J) (oK : Ordered K) (i : Inside I A)
    (j : Inside J B) (k : Inside K D) (g : Overlap (I.mul J) K) (n m : Nat) :
    Overlap ((((sqrt A hA).map n).toFun I).mul (((sqrt B hB).map n).toFun J))
      (((sqrt D h).map m).toFun K) :=
  let U := ((sqrt A hA).map n).toFun I
  let V := ((sqrt B hB).map n).toFun J
  have oU : Ordered U := ((sqrt A hA).map n).ordered I oI i
  have oV : Ordered V := ((sqrt B hB).map n).ordered J oJ j
  have bU := sqrt_bounds hA oI i n
  have bV := sqrt_bounds hB oJ j n
  have same := RatioInterval.mul_same_of_nonneg bU.left bV.left oU oV
  have swap : Same ((U.mul U).mul (V.mul V)) ((U.mul V).mul (U.mul V)) :=
    RatioInterval.same_symm (RatioInterval.same_trans (RatioInterval.mul_assoc U V (U.mul V))
      (RatioInterval.same_trans (RatioInterval.mul_congr (RatioInterval.same_refl U)
          (RatioInterval.same_trans (RatioInterval.same_symm (RatioInterval.mul_assoc V U V))
            (RatioInterval.same_trans (RatioInterval.mul_congr (RatioInterval.mul_comm V U)
                (RatioInterval.same_refl V)) (RatioInterval.mul_assoc U V V))))
        (RatioInterval.same_symm (RatioInterval.mul_assoc U U (V.mul V)))))
  have whole : Inside (I.mul J) ((U.mul V).mul (U.mul V)) :=
    RatioInterval.inside_congr (RatioInterval.same_refl _) swap
      (RatioInterval.mul_inside oI oJ (inside_sqrt_mul_self hA oI i n)
        (inside_sqrt_mul_self hB oJ j n))
  overlap_of_square h oK k (RatioInterval.ordered_mul U V)
    (FiniteRatio.le_trans (FiniteRatio.mul_nonneg bU.left bV.left)
      (FiniteRatio.ge_of_equivalent same.left))
    (RatioInterval.Sequence.overlap_mono g whole (RatioInterval.inside_refl K)) m

end Value

end Omega.SquareRoot

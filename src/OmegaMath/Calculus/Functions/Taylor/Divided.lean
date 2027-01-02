/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.DFiniteJet.Coefficients
public import OmegaMath.Calculus.Functions.Elementary.Agreement
public import OmegaMath.Calculus.Functions.Taylor.Comparison
public import OmegaMath.Calculus.PolynomialError.Stream

/-!
Omega original.

Successive derivatives, divided derivatives and the remainder of a Taylor polynomial as a function
of its centre. The functions `G 0, G 1, …` are the divided derivatives of `G 0` if the derivative of
`G k` is `(k + 1) G (k + 1)`; for ordinary derivatives `F 0, F 1, …` these are the functions
`F k / k!`. For a fixed rational `b` the Taylor polynomial at the centre `y` with value read at `b`,
`G 0 (y) + G 1 (y) (b - y) + … + G (n - 1) (y) (b - y) ^ (n - 1)`, has the derivative
`n G n (y) (b - y) ^ (n - 1)` as a function of `y`.
-/

noncomputable section

@[expose] public section

namespace Omega.JetSeq

open FiniteRatio (natDiv equivalent_trans)

/-- `(n + 1) (1 / (n + 1)!)` is `1 / n!`. -/
theorem succ_mul_factorial (n : Nat) :
    FiniteRatio.Equivalent ((natDiv n.succ Nat.one).mul (natDiv Nat.one (factorial n.succ)))
      (natDiv Nat.one (factorial n)) :=
  have pos (n : Nat) : Nat.lt Nat.zero (factorial n) := Nat.zero_lt_succ _
  equivalent_trans (FiniteRatio.natDiv_mul n.succ Nat.one Nat.zero_lt_one (pos n.succ))
    ((FiniteRatio.natDiv_equivalent_iff (Arithmetic.mul_pos Nat.zero_lt_one (pos n.succ))
        (pos n)).mpr
      ((congrArg (fun t => Nat.mul t (factorial n)) (Nat.mul_one n.succ)).trans
        ((factorial_succ n).symm.trans ((Nat.one_mul _).symm.trans (Nat.one_mul _).symm))))

end Omega.JetSeq

namespace Omega.Integral

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one natDiv equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered Overlap Mem Same point inside_trans inside_refl same_symm
  same_trans same_refl)
open RatioInterval.Sequence (Convergent)
open RatioPolynomial (ratios ratiosLaws intervalPow)
open JetSeq (factorial succ_mul_factorial)

namespace StreamExtension

variable {D D' K : RatioInterval}

/-! ### Values of operations at a rational point -/

/-- The sum of points of two values is a point of the value of the sum. -/
theorem mem_value_add {F G : StreamExtension D} {x r s : FiniteRatio} {n : Nat}
    (hx : Inside (point x) D) (hr : Mem r (F.value x n)) (hs : Mem s (G.value x n)) :
    Mem (r.add s) ((F.add G).value x n) :=
  RatioInterval.mem_add_of_ordered (F.ordered_value hx n) (G.ordered_value hx n) hr hs

/-- Two stream extensions agree on `K` if their values have a common rational point at every
rational point of `K` and every level. -/
theorem Agree.of_mem {F : StreamExtension D} {G : StreamExtension D'} (hD : Inside K D)
    (hD' : Inside K D') (h : ∀ x, Inside (point x) K → ∀ n,
      Exists (fun r => And (Mem r (F.value x n)) (Mem r (G.value x n)))) : F.Agree G K :=
  fun x hx n => (h x hx n).elim (fun _ hr => RatioInterval.overlap_of_mem
    (F.ordered_value (inside_trans hx hD) n) (G.ordered_value (inside_trans hx hD') n)
    hr.left hr.right)

/-! ### Powers of `b - y` -/

/-- The function `y ↦ (b - y) ^ k`. -/
def power (D : RatioInterval) (b : FiniteRatio) (k : Nat) : StreamExtension D :=
  Nat.rec (motive := fun _ => StreamExtension D) (constant D one)
    (fun _ P => (reflection b D).mul P) k

/-- The function `y ↦ k (b - y) ^ (k - 1)`, which is zero for `k = 0`. -/
def weight (D : RatioInterval) (b : FiniteRatio) (k : Nat) : StreamExtension D :=
  Nat.rec (motive := fun _ => StreamExtension D) (constant D zero)
    (fun k _ => (power D b k).smul (natDiv k.succ Nat.one)) k

/-- The number `k q ^ (k - 1)`, which is zero for `k = 0`. -/
def powerRate (q : FiniteRatio) (k : Nat) : FiniteRatio :=
  Nat.rec (motive := fun _ => FiniteRatio) zero
    (fun k _ => (natDiv k.succ Nat.one).mul (ratios.pow q k)) k

/-- The value of `(b - y) ^ k` is the power of the interval value of `b - y`. -/
theorem toFun_power (b : FiniteRatio) (k n : Nat) (I : RatioInterval) :
    Eq (((power D b k).map n).toFun I) (intervalPow ((point b).add I.neg) k) :=
  Nat.rec (motive := fun k =>
      Eq (((power D b k).map n).toFun I) (intervalPow ((point b).add I.neg) k)) rfl
    (fun _ ih => congrArg (fun J => ((point b).add I.neg).mul J) ih) k

/-- The interval power of a rational number is its power. -/
theorem intervalPow_point (h : FiniteRatio) (k : Nat) :
    Same (intervalPow (point h) k) (point (ratios.pow h k)) :=
  Nat.rec (motive := fun k => Same (intervalPow (point h) k) (point (ratios.pow h k)))
    (same_refl _) (fun _ ih => same_trans (RatioInterval.mul_congr (same_refl _) ih)
      (point_mul_point _ _)) k

/-- Interval powers of equal intervals are equal. -/
theorem intervalPow_congr {H H' : RatioInterval} (h : Same H H') (k : Nat) :
    Same (intervalPow H k) (intervalPow H' k) :=
  Nat.rec (motive := fun k => Same (intervalPow H k) (intervalPow H' k)) (same_refl _)
    (fun _ ih => RatioInterval.mul_congr h ih) k

/-- The value of `y ↦ (b - y) ^ k` at a rational `y` is the rational number `(b - y) ^ k`. -/
theorem value_power (b y : FiniteRatio) (k n : Nat) :
    Same ((power D b k).value y n) (point (ratios.pow (b.sub y) k)) :=
  Eq.subst (motive := fun J => Same J (point (ratios.pow (b.sub y) k)))
    (toFun_power b k n (point y)).symm (intervalPow_point (b.sub y) k)

/-- The value of `y ↦ k (b - y) ^ (k - 1)` at a rational `y` is the rational number
`k (b - y) ^ (k - 1)`. -/
theorem value_weight (b y : FiniteRatio) (k n : Nat) :
    Same ((weight D b k).value y n) (point (powerRate (b.sub y) k)) :=
  Nat.casesOn (motive := fun k =>
      Same ((weight D b k).value y n) (point (powerRate (b.sub y) k))) k (same_refl _)
    (fun k => same_trans (RatioInterval.mul_congr (same_refl _) (value_power b y k n))
      (point_mul_point _ _))

private theorem mem_of_same_point {r : FiniteRatio} {I : RatioInterval} (h : Same I (point r)) :
    Mem r I :=
  RatioInterval.mem_of_same (same_symm h) (RatioInterval.mem_point r)

private theorem mul_powerRate (q : FiniteRatio) (k : Nat) :
    Equivalent ((ratios.pow q k).add (q.mul (powerRate q k))) (powerRate q k.succ) :=
  have step : Equivalent (q.mul (powerRate q k)) (ratios.nsmul k (ratios.pow q k)) :=
    Nat.casesOn (motive := fun k =>
        Equivalent (q.mul (powerRate q k)) (ratios.nsmul k (ratios.pow q k))) k
      (FiniteRatio.mul_zero q)
      (fun k => equivalent_trans (FiniteRatio.mul_congr (equivalent_refl q)
          (equivalent_symm (nsmul_eq k.succ _)))
        (equivalent_symm (ratiosLaws.nsmul_mul_right k.succ q (ratios.pow q k))))
  equivalent_trans (FiniteRatio.add_congr (equivalent_refl _) step)
    (equivalent_trans (ratiosLaws.add_comm _ _) (nsmul_eq k.succ (ratios.pow q k)))

private theorem primitive_reflection (b : FiniteRatio) :
    (constant D one.neg).Primitive (reflection b D).value D :=
  fun x y _ _ _ =>
    have e : Equivalent ((b.add y.neg).add (b.add x.neg).neg) ((y.sub x).mul one.neg) :=
      prove rationalRing rationalRingLaws
        (.cons b (.cons y (.cons x (Variables.nil rationalRing))))
        (.add (.add e0 (.neg e1)) (.neg (.add e0 (.neg e2))))
        (.mul (.sub e1 e2) (.neg .one)) rfl
    RatioInterval.overlap_congr (same_refl _)
      (same_trans (RatioInterval.Sequence.point_congr e) (same_symm (point_mul_point _ _)))
      ((RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_point _))

/-- The derivative of `y ↦ (b - y) ^ k` is `y ↦ -k (b - y) ^ (k - 1)`. -/
theorem primitive_power (b : FiniteRatio) (k : Nat) :
    (weight D b k).neg.Primitive (power D b k).value D :=
  Nat.rec (motive := fun k => (weight D b k).neg.Primitive (power D b k).value D)
    ((primitive_constant D one).of_agree (inside_refl D) (inside_refl D)
      (fun _ hx => (constant D one).convergent_value hx)
      (.of_mem (inside_refl D) (inside_refl D) (fun _ _ _ => Exists.intro zero
        (And.intro (RatioInterval.mem_point zero)
          (RatioInterval.mem_congr (FiniteRatio.neg_zero) (RatioInterval.mem_neg_iff.mpr
            (RatioInterval.mem_point zero)))))))
    (fun k ih => ((primitive_reflection b).mul (inside_refl D) ih).of_agree (inside_refl D)
      (inside_refl D) (fun _ hx => (power D b k.succ).convergent_value hx)
      (.of_mem (inside_refl D) (inside_refl D) (fun y hy n =>
        let q := b.sub y
        have e : Equivalent ((one.neg.mul (ratios.pow q k)).add (q.mul (powerRate q k).neg))
            (powerRate q k.succ).neg :=
          equivalent_trans (prove rationalRing rationalRingLaws
            (.cons (ratios.pow q k) (.cons q (.cons (powerRate q k) (Variables.nil rationalRing))))
            (.add (.mul (.neg .one) e0) (.mul e1 (.neg e2)))
            (.neg (.add e0 (.mul e1 e2))) rfl) (FiniteRatio.neg_congr (mul_powerRate q k))
        Exists.intro ((one.neg.mul (ratios.pow q k)).add (q.mul (powerRate q k).neg))
          (And.intro
            (mem_value_add (F := (constant D one.neg).mul (power D b k))
              (G := (reflection b D).mul (weight D b k).neg) hy
              (RatioInterval.mem_mul (RatioInterval.mem_point _)
                (mem_of_same_point (value_power b y k n)))
              (RatioInterval.mem_mul (RatioInterval.mem_point _)
                (RatioInterval.mem_neg_iff.mpr (mem_of_same_point (value_weight b y k n)))))
            (RatioInterval.mem_congr (equivalent_symm e) (RatioInterval.mem_neg_iff.mpr
              (mem_of_same_point (value_weight b y k.succ n))))))))
    k

/-- The derivative of `y ↦ -(b - y) ^ k` is `y ↦ k (b - y) ^ (k - 1)`. -/
theorem primitive_neg_power (b : FiniteRatio) (k : Nat) :
    (weight D b k).Primitive (fun y => RatioInterval.Sequence.neg ((power D b k).value y)) D :=
  (primitive_power b k).neg.of_agree (inside_refl D) (inside_refl D)
    (fun _ hx => ((power D b k).convergent_value hx).neg)
    (.of_mem (inside_refl D) (inside_refl D) (fun y _ n =>
      have m : Mem (powerRate (b.sub y) k) ((weight D b k).value y n) :=
        mem_of_same_point (value_weight b y k n)
      Exists.intro (powerRate (b.sub y) k) (And.intro
        (RatioInterval.mem_congr (FiniteRatio.neg_neg _)
          (RatioInterval.mem_neg_iff.mpr (RatioInterval.mem_neg_iff.mpr m))) m)))

/-! ### Divided derivatives -/

/-- The functions `F 0, …, F n` are successive derivatives on `K`: each is a derivative of the one
before. -/
def Successive (F : Nat → StreamExtension D) (n : Nat) (K : RatioInterval) : Prop :=
  ∀ k, Nat.lt k n → (F k.succ).Primitive (F k).value K

/-- The functions `G 0, …, G n` are the divided derivatives of `G 0` on `K`: for `k < n` the
derivative of `G k` is `(k + 1) G (k + 1)`. -/
def DividedDerivatives (G : Nat → StreamExtension D) (n : Nat) (K : RatioInterval) : Prop :=
  ∀ k, Nat.lt k n → ((G k.succ).smul (natDiv k.succ Nat.one)).Primitive (G k).value K

/-- The functions `F k / k!`. -/
def divided (F : Nat → StreamExtension D) (k : Nat) : StreamExtension D :=
  (F k).smul (natDiv Nat.one (factorial k))

/-- If `F 0, …, F n` are successive derivatives, then the functions `F k / k!` are divided
derivatives. -/
theorem Successive.dividedDerivatives {F : Nat → StreamExtension D} {n : Nat} (hK : Inside K D)
    (h : Successive F n K) : DividedDerivatives (divided F) n K :=
  fun k hk x y l g m => RatioInterval.overlap_congr (same_refl _)
    (RatioInterval.mul_congr (same_refl _) (same_symm
      (same_trans (same_symm (RatioInterval.mul_assoc _ _ _))
        (RatioInterval.mul_congr (same_trans (point_mul_point _ _)
          (RatioInterval.Sequence.point_congr (succ_mul_factorial k))) (same_refl _)))))
    ((h k hk).smul (natDiv Nat.one (factorial k))
      (fun _ hx => (F k).ordered_value (inside_trans hx hK)) x y l g m)

/-! ### The remainder as a function of the centre -/

/-- The interval value of the Taylor polynomial with terms below order `n`: the sum over `k < n` of
the value of `G k` at level `m` on `I` times the power `H ^ k`. -/
def taylorSum (G : Nat → StreamExtension D) (n m : Nat) (I H : RatioInterval) : RatioInterval :=
  Nat.rec (motive := fun _ => RatioInterval) (point zero)
    (fun k sum => sum.add ((((G k).map m).toFun I).mul (intervalPow H k))) n

/-- The Taylor polynomial with terms below order `n`, read at the fixed number `b`, as a function of
its centre `y`. -/
def centred (G : Nat → StreamExtension D) (b : FiniteRatio) (n : Nat) : StreamExtension D :=
  Nat.rec (motive := fun _ => StreamExtension D) (constant D zero)
    (fun k S => S.add ((G k).mul (power D b k))) n

/-- The value of the Taylor polynomial at the centre `I`, read at `b`, is the interval Taylor
polynomial with the step `b - I`. -/
theorem toFun_centred (G : Nat → StreamExtension D) (b : FiniteRatio) (n m : Nat)
    (I : RatioInterval) :
    Eq (((centred G b n).map m).toFun I) (taylorSum G n m I ((point b).add I.neg)) :=
  Nat.rec (motive := fun n =>
      Eq (((centred G b n).map m).toFun I) (taylorSum G n m I ((point b).add I.neg))) rfl
    (fun k ih => (congrArg (fun J => J.add
        ((((G k).map m).toFun I).mul (((power D b k).map m).toFun I))) ih).trans
      (congrArg (fun P => (taylorSum G k m I ((point b).add I.neg)).add
        ((((G k).map m).toFun I).mul P)) (toFun_power b k m I))) n

/-- The interval Taylor polynomials for equal steps are equal. -/
theorem taylorSum_congr (G : Nat → StreamExtension D) (n m : Nat) (I : RatioInterval)
    {H H' : RatioInterval} (h : Same H H') : Same (taylorSum G n m I H) (taylorSum G n m I H') :=
  Nat.rec (motive := fun n => Same (taylorSum G n m I H) (taylorSum G n m I H')) (same_refl _)
    (fun k ih => RatioInterval.add_congr ih
      (RatioInterval.mul_congr (same_refl _) (intervalPow_congr h k))) n

/-- As a function of its centre `y`, the Taylor polynomial with terms below order `n` has the
derivative `G n (y) n (b - y) ^ (n - 1)`. -/
theorem primitive_centred {G : Nat → StreamExtension D} {n : Nat} (hK : Inside K D)
    (c : DividedDerivatives G n K) (b : FiniteRatio) :
    ((G n).mul (weight D b n)).Primitive (centred G b n).value K :=
  Nat.rec (motive := fun n => DividedDerivatives G n K →
      ((G n).mul (weight D b n)).Primitive (centred G b n).value K)
    (fun _ => ((primitive_constant D zero).restrict hK).of_agree hK hK
      (fun _ hx => (constant D zero).convergent_value (inside_trans hx hK))
      (.of_mem hK hK (fun x _ n => Exists.intro (((G Nat.zero).value x n).lower.mul zero)
        (And.intro (RatioInterval.mem_congr (equivalent_symm (FiniteRatio.mul_zero _))
            (RatioInterval.mem_point zero))
          (RatioInterval.mem_mul (RatioInterval.mem_lower _) (RatioInterval.mem_point zero))))))
    (fun n ih c => ((ih (fun k hk => c k (Nat.lt_trans hk (Nat.lt_succ_self n)))).add hK
        ((c n (Nat.lt_succ_self n)).mul hK ((primitive_power b n).restrict hK))).of_agree hK hK
      (fun _ hx => (centred G b n.succ).convergent_value (inside_trans hx hK))
      (.of_mem hK hK (fun y hy m =>
        let a := ((G n).value y m).lower
        let e := ((G n.succ).value y m).lower
        let p := ratios.pow (b.sub y) n
        let r := powerRate (b.sub y) n
        let s := natDiv n.succ Nat.one
        have i := inside_trans hy hK
        have ma : Mem a ((G n).value y m) := RatioInterval.mem_lower _
        have me : Mem e ((G n.succ).value y m) := RatioInterval.mem_lower _
        have mp : Mem p ((power D b n).value y m) := mem_of_same_point (value_power b y n m)
        have mr : Mem r ((weight D b n).value y m) := mem_of_same_point (value_weight b y n m)
        have ring : Equivalent (e.mul (s.mul p))
            ((a.mul r).add (((s.mul e).mul p).add (a.mul r.neg))) :=
          prove rationalRing rationalRingLaws
            (.cons a (.cons e (.cons p (.cons r (.cons s (Variables.nil rationalRing))))))
            (.mul e1 (.mul e4 e2))
            (.add (.mul e0 e3) (.add (.mul (.mul e4 e1) e2) (.mul e0 (.neg e3)))) rfl
        Exists.intro (e.mul (s.mul p)) (And.intro
          (RatioInterval.mem_congr (equivalent_symm ring)
            (mem_value_add (F := (G n).mul (weight D b n))
              (G := (((G n.succ).smul s).mul (power D b n)).add ((G n).mul (weight D b n).neg)) i
              (RatioInterval.mem_mul ma mr)
              (mem_value_add (F := ((G n.succ).smul s).mul (power D b n))
                (G := (G n).mul (weight D b n).neg) i
                (RatioInterval.mem_mul (RatioInterval.mem_mul (RatioInterval.mem_point s) me) mp)
                (RatioInterval.mem_mul ma (RatioInterval.mem_neg_iff.mpr mr)))))
          (RatioInterval.mem_mul me (RatioInterval.mem_mul (RatioInterval.mem_point s) mp))))))
    n c

end StreamExtension

end Omega.Integral

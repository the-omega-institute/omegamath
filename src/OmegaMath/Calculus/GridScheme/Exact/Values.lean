/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Agreement
public import OmegaMath.Calculus.Functions.Taylor.Ordinary
public import OmegaMath.Calculus.GridScheme.Exact.Taylor

/-!
Omega original.

Values of stream functions as real numbers, and the Taylor formula for them. At every rational point
of its domain a stream function has a real number as value; sums, products, negatives and
compositions have the expected values, and functions that agree have equal values. If functions
`F 0, F 1, …` are successive derivatives and the absolute value of the last one is at most `M`, then
the value of `F 0` at `x + h` is near its Taylor polynomial of first or third order at `x`.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral.StreamExtension

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one natDiv)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open RatioInterval (Inside Ordered Mem point inside_trans inside_refl)
open RatioInterval.Sequence (Approximates Convergent RealNumber const overlap_trans_of_convergent)
open RatioInterval.Sequence.RealNumber (Near Equal ring ringLaws ofRatio)
open RatioInterval.Sequence.RealNumber (approximates_add approximates_mul approximates_neg)
open GridScheme (eqv_of_certificate)
open RatioPolynomial (ratios intervalPow)
open JetSeq (factorial)

variable {D D' E : RatioInterval} {x y : FiniteRatio}

/-! ### The value as a real number -/

/-- The value of a stream function at a rational point of its domain, as a real number. -/
def real (F : StreamExtension D) (h : Inside (point x) D) : RealNumber :=
  ⟨F.stream x, F.isDyadic_stream h⟩

/-- The lower endpoints of the values at the levels `0, 1, 2, …` approximate the value. -/
theorem approximates_value (F : StreamExtension D) (h : Inside (point x) D) :
    Approximates (fun n => (F.value x n).lower) (F.value x) :=
  Approximates.lower (F.ordered_value h) (F.nested_value h)

/-- The lower endpoints of the values approximate the real number. -/
theorem approximates_real (F : StreamExtension D) (h : Inside (point x) D) :
    Approximates (fun n => (F.value x n).lower) (F.real h).val :=
  (F.approximates_value h).sample _

/-- The intervals of the value and of the real number overlap. -/
theorem overlap_real (F : StreamExtension D) (h : Inside (point x) D) :
    RatioInterval.Sequence.Overlap (F.real h).val (F.value x) :=
  (F.approximates_real h).overlap (F.approximates_value h) (N := Nat.zero)
    (fun _ _ => equivalent_refl _)

/-- Overlapping values give equal real numbers. -/
theorem real_congr {F : StreamExtension D} {G : StreamExtension D'} (hx : Inside (point x) D)
    (hy : Inside (point y) D') (e : RatioInterval.Sequence.Overlap (F.value x) (G.value y)) :
    Equal (F.real hx) (G.real hy) :=
  RatioInterval.Sequence.overlap_sample (F.nested_value hx) (G.nested_value hy) e _ _

/-- Equal real numbers have overlapping values. -/
theorem overlap_of_real {F : StreamExtension D} {G : StreamExtension D'} {hx : Inside (point x) D}
    {hy : Inside (point y) D'} (e : Equal (F.real hx) (G.real hy)) :
    RatioInterval.Sequence.Overlap (F.value x) (G.value y) :=
  overlap_trans_of_convergent (F.nested_value hx) (F.real hx).property.convergent
    (G.nested_value hy) (RatioInterval.Sequence.overlap_symm (F.overlap_real hx))
    (overlap_trans_of_convergent (F.real hx).property.nested (G.real hy).property.convergent
      (G.nested_value hy) e (G.overlap_real hy))

/-- The value of a sum is the sum of the values. -/
theorem real_add {F G : StreamExtension D} (h : Inside (point x) D) {a b : RealNumber}
    (ha : Equal (F.real h) a) (hb : Equal (G.real h) b) :
    Equal ((F.add G).real h) (ring.add a b) :=
  ringLaws.trans (((F.approximates_value h).add (G.approximates_value h)).sample _ |>.overlap
    (approximates_add (F.approximates_real h) (G.approximates_real h)) (N := Nat.zero)
    (fun _ _ => equivalent_refl _)) (ringLaws.add_congr ha hb)

/-- The value of a product is the product of the values. -/
theorem real_mul {F G : StreamExtension D} (h : Inside (point x) D) {a b : RealNumber}
    (ha : Equal (F.real h) a) (hb : Equal (G.real h) b) :
    Equal ((F.mul G).real h) (ring.mul a b) :=
  ringLaws.trans (((F.approximates_value h).mul (G.approximates_value h)).sample _ |>.overlap
    (approximates_mul (F.approximates_real h) (G.approximates_real h)) (N := Nat.zero)
    (fun _ _ => equivalent_refl _)) (ringLaws.mul_congr ha hb)

/-- The value of a negative is the negative of the value. -/
theorem real_neg {F : StreamExtension D} (h : Inside (point x) D) {a : RealNumber}
    (ha : Equal (F.real h) a) : Equal (F.neg.real h) (ring.neg a) :=
  ringLaws.trans ((F.approximates_value h).neg.sample _ |>.overlap
    (approximates_neg (F.approximates_real h)) (N := Nat.zero)
    (fun _ _ => equivalent_refl _)) (ringLaws.neg_congr ha)

/-- The value of a rational constant. -/
theorem real_constant (c : FiniteRatio) (h : Inside (point x) D) :
    Equal ((constant D c).real h) (ofRatio c) :=
  ringLaws.refl (ofRatio c)

/-- The value of the identity. -/
theorem real_identity (h : Inside (point x) D) : Equal ((identity D).real h) (ofRatio x) :=
  ringLaws.refl (ofRatio x)

/-- The value of the constant function whose value is a real number. -/
theorem real_ofStream (c : RealNumber) (h : Inside (point x) D) :
    Equal ((ofStream D c.val c.property).real h) c :=
  RatioInterval.Sequence.overlap_sample c.property.nested c.property.nested (ringLaws.refl c) _
    (fun n => n)

/-! ### The value at a real number -/

/-- The value of a stream function at the real number `r`; outside the domain the nearest point of
the domain is taken. -/
def atReal (G : StreamExtension E) (o : Ordered E) (r : RealNumber) : RealNumber :=
  ⟨G.eval (clamped E r.val),
    G.isDyadic_eval (isDyadic_clamped r.property) (clamped_inside o r.val)⟩

/-- Functions that agree have equal values at equal real numbers. -/
theorem atReal_congr {G H : StreamExtension E} (o : Ordered E) (a : G.Agree H E)
    {r s : RealNumber} (e : Equal r s) : Equal (G.atReal o r) (H.atReal o s) :=
  overlap_eval G H a (isDyadic_clamped r.property) (isDyadic_clamped s.property)
    (clamped_inside o r.val) (clamped_inside o s.val) (overlap_clamped e)

/-- The value of a composition is the value of the outer function at the value of the inner one. -/
theorem real_compose (G : StreamExtension E) (o : Ordered E) {F : StreamExtension D}
    {q : Ordered D → Ordered E} (h : Inside (point x) D) {r : RealNumber}
    (e : Equal (F.real h) r) : Equal ((G.compose F q).real h) (G.atReal o r) :=
  have near : RatioInterval.Sequence.Overlap (F.value x) r.val :=
    overlap_trans_of_convergent (F.nested_value h) (F.real h).property.convergent
      r.property.nested (RatioInterval.Sequence.overlap_symm (F.overlap_real h)) e
  have cr := isDyadic_clamped (D := E) r.property
  have cF := (F.confine E).convergent_value h
  RatioInterval.Sequence.overlap_sample ((G.compose F q).nested_value h)
    (G.nested_along cr.ordered cr.nested (clamped_inside o r.val))
    (G.overlap_along G
      (fun _ hp => RatioInterval.Sequence.overlap_self_iff.mpr (G.ordered_value hp))
      cF.ordered cr.ordered (fun _ => confineInterval_inside o _) (clamped_inside o r.val)
      (overlap_clamped near)) _ _

/-- The value of a product at a real number. -/
theorem atReal_mul (G H : StreamExtension E) (o : Ordered E) (r : RealNumber) :
    Equal ((G.mul H).atReal o r) (ring.mul (G.atReal o r) (H.atReal o r)) :=
  have c := isDyadic_clamped (D := E) r.property
  have i := clamped_inside o r.val
  have a (K : StreamExtension E) := Approximates.lower (K.ordered_along c.ordered i)
    (K.nested_along c.ordered c.nested i)
  ((a G).mul (a H)).sample _ |>.overlap
    (approximates_mul (x := G.atReal o r) (y := H.atReal o r) ((a G).sample _) ((a H).sample _))
    (N := Nat.zero) (fun _ _ => equivalent_refl _)

/-- The value of a sum at a real number. -/
theorem atReal_add (G H : StreamExtension E) (o : Ordered E) (r : RealNumber) :
    Equal ((G.add H).atReal o r) (ring.add (G.atReal o r) (H.atReal o r)) :=
  have c := isDyadic_clamped (D := E) r.property
  have i := clamped_inside o r.val
  have a (K : StreamExtension E) := Approximates.lower (K.ordered_along c.ordered i)
    (K.nested_along c.ordered c.nested i)
  ((a G).add (a H)).sample _ |>.overlap
    (approximates_add (x := G.atReal o r) (y := H.atReal o r) ((a G).sample _) ((a H).sample _))
    (N := Nat.zero) (fun _ _ => equivalent_refl _)

/-- The value of a negative at a real number. -/
theorem atReal_neg (G : StreamExtension E) (o : Ordered E) (r : RealNumber) :
    Equal (G.neg.atReal o r) (ring.neg (G.atReal o r)) :=
  have c := isDyadic_clamped (D := E) r.property
  have i := clamped_inside o r.val
  have a := Approximates.lower (G.ordered_along c.ordered i) (G.nested_along c.ordered c.nested i)
  a.neg.sample _ |>.overlap (approximates_neg (x := G.atReal o r) (a.sample _)) (N := Nat.zero)
    (fun _ _ => equivalent_refl _)

/-- The value of a rational constant at a real number. -/
theorem atReal_constant (c : FiniteRatio) (o : Ordered E) (r : RealNumber) :
    Equal ((constant E c).atReal o r) (ofRatio c) :=
  ringLaws.refl (ofRatio c)

/-- The value of the identity at a real number of the domain is this number. -/
theorem atReal_identity (o : Ordered E) {r : RealNumber}
    (h : ∀ n, RatioInterval.Overlap (r.val n) E) : Equal ((identity E).atReal o r) r :=
  have c := isDyadic_clamped (D := E) r.property
  RatioInterval.Sequence.overlap_sample c.nested r.property.nested
    (overlap_clamped_self r.property.ordered h) _ (fun n => n)

/-- The value at a rational number of the domain, taken as a real number, is the value at the
rational point. -/
theorem atReal_ofRatio (G : StreamExtension E) (o : Ordered E) (h : Inside (point y) E) :
    Equal (G.atReal o (ofRatio y)) (G.real h) :=
  let r := ofRatio y
  have c := isDyadic_clamped (D := E) r.property
  RatioInterval.Sequence.overlap_sample (G.nested_along c.ordered c.nested (clamped_inside o r.val))
    (G.nested_value h) (G.overlap_along G
      (fun _ hp => RatioInterval.Sequence.overlap_self_iff.mpr (G.ordered_value hp)) c.ordered
      r.property.ordered (clamped_inside o r.val) (fun _ => h)
      (overlap_clamped_self r.property.ordered (fun _ => And.intro h.right h.left))) _ _

/-- The value at a real number overlaps the values along the argument, cut off at the endpoints of
the domain. -/
theorem overlap_atReal (F : StreamExtension D) (o : Ordered D) (r : RealNumber) :
    RatioInterval.Sequence.Overlap (F.along (clamped D r.val)) (F.atReal o r).val :=
  have c := isDyadic_clamped (D := D) r.property
  have i := clamped_inside o r.val
  have a := Approximates.lower (F.ordered_along c.ordered i) (F.nested_along c.ordered c.nested i)
  a.overlap (a.sample _) (N := Nat.zero) (fun _ _ => equivalent_refl _)

/-- The value of a composition at a real number is the value of the outer function at the value of
the inner one. -/
theorem atReal_compose (G : StreamExtension E) (o : Ordered E) (F : StreamExtension D)
    (oD : Ordered D) {q : Ordered D → Ordered E} (r : RealNumber) :
    Equal ((G.compose F q).atReal oD r) (G.atReal o (F.atReal oD r)) :=
  have c := isDyadic_clamped (D := D) r.property
  have i := clamped_inside oD r.val
  have cr := isDyadic_clamped (D := E) (F.atReal oD r).property
  have cF := (F.confine E).convergent_along c.convergent i
  RatioInterval.Sequence.overlap_sample ((G.compose F q).nested_along c.ordered c.nested i)
    (G.nested_along cr.ordered cr.nested (clamped_inside o (F.atReal oD r).val))
    (G.overlap_along G
      (fun _ hp => RatioInterval.Sequence.overlap_self_iff.mpr (G.ordered_value hp))
      cF.ordered cr.ordered (fun _ => confineInterval_inside o _)
      (clamped_inside o (F.atReal oD r).val) (overlap_clamped (F.overlap_atReal oD r))) _ _

/-- If the values of `F` at the rational points of `D` lie in `E`, every interval of a value at a
real number meets `E`. -/
theorem atReal_staysIn {F : StreamExtension D} (o : Ordered D) (s : F.StaysIn D E) (r : RealNumber)
    (n : Nat) : RatioInterval.Overlap ((F.atReal o r).val n) E :=
  have c := isDyadic_clamped (D := D) r.property
  have i := clamped_inside o r.val
  overlap_trans_of_convergent (K := fun _ => E) (F.atReal o r).property.nested
    (F.convergent_along c.convergent i) (fun _ _ _ => inside_refl _)
    (RatioInterval.Sequence.overlap_symm (F.overlap_atReal o r))
    (fun m => RatioInterval.Sequence.overlap_mono
      (s (clamped D r.val m).lower (inside_trans (RatioInterval.Sequence.left_inside (c.ordered m))
        (i m)) m)
      ((F.map m).inside _ _ (RatioInterval.ordered_point _)
        (RatioInterval.Sequence.left_inside (c.ordered m)) (i m))
      (inside_refl _)) n

/-- Every interval of a value at a real number meets the interval that is symmetric to zero and has
the computed bound of the function as its upper end. -/
theorem atReal_bound (F : StreamExtension D) (o : Ordered D) (r : RealNumber) (n : Nat) :
    RatioInterval.Overlap ((F.atReal o r).val n) (RatioInterval.ball F.bound) :=
  atReal_staysIn o (fun _ hx n =>
    RatioInterval.overlap_of_inside (F.ordered_value hx n) (inside_refl _)
      (RatioInterval.inside_ball
        (F.magnitude_le_bound (RatioInterval.ordered_point _) hx n))) r n

/-- Two functions whose values at overlapping intervals overlap have the same value at every real
number that lies in both domains. -/
theorem atReal_of_overlap {G : StreamExtension D} {H : StreamExtension E} (o : Ordered D)
    (o' : Ordered E) (a : ∀ I J, Ordered I → Ordered J → Inside I D → Inside J E →
      RatioInterval.Overlap I J → ∀ n,
        RatioInterval.Overlap ((G.map n).toFun I) ((H.map n).toFun J))
    {r s : RealNumber} (e : Equal r s) (h : ∀ n, RatioInterval.Overlap (r.val n) D)
    (h' : ∀ n, RatioInterval.Overlap (s.val n) E) : Equal (G.atReal o r) (H.atReal o' s) :=
  have c := isDyadic_clamped (D := D) r.property
  have c' := isDyadic_clamped (D := E) s.property
  have near : RatioInterval.Sequence.Overlap (clamped D r.val) (clamped E s.val) :=
    overlap_trans_of_convergent c.nested r.property.convergent c'.nested
      (overlap_clamped_self r.property.ordered h)
      (overlap_trans_of_convergent r.property.nested s.property.convergent c'.nested e
        (RatioInterval.Sequence.overlap_symm (overlap_clamped_self s.property.ordered h')))
  RatioInterval.Sequence.overlap_sample (G.nested_along c.ordered c.nested (clamped_inside o r.val))
    (H.nested_along c'.ordered c'.nested (clamped_inside o' s.val))
    (fun n => a _ _ (c.ordered n) (c'.ordered n) (clamped_inside o r.val n)
      (clamped_inside o' s.val n) (near n) n) _ _

/-! ### Bounds of values -/

/-- A real number that overlaps a convergent sequence whose intervals all meet `[-M, M]` is within
`M` of zero. -/
theorem near_zero_of_overlap {r : RealNumber} {S : Nat → RatioInterval} {M : FiniteRatio}
    (c : Convergent S) (e : RatioInterval.Sequence.Overlap r.val S)
    (b : ∀ m, RatioInterval.Overlap (S m) (RatioInterval.ball M)) : Near r zero M := fun k =>
  RatioInterval.overlap_congr (J := RatioInterval.ball M) (RatioInterval.same_refl _)
    (And.intro (prove rationalRing rationalRingLaws (.cons M (Variables.nil rationalRing)) (.neg e0)
        (.sub .zero e0) rfl) (prove rationalRing rationalRingLaws (.cons M (Variables.nil
        rationalRing)) e0 (.add .zero e0) rfl))
    (overlap_trans_of_convergent (K := fun _ => RatioInterval.ball M) r.property.nested c
      (fun _ _ _ => inside_refl _) e b k)

/-- The value at `x` is within `M` of zero exactly when all its intervals meet `[-M, M]`. -/
theorem near_zero_iff (F : StreamExtension D) (h : Inside (point x) D) {M : FiniteRatio} :
    Iff (Near (F.real h) zero M)
      (∀ n, RatioInterval.Overlap (F.value x n) (RatioInterval.ball M)) :=
  Iff.intro
    (fun b => overlap_trans_of_convergent (K := fun _ => RatioInterval.ball M) (F.nested_value h)
      (F.real h).property.convergent (fun _ _ _ => inside_refl _)
      (RatioInterval.Sequence.overlap_symm (F.overlap_real h))
      (fun k => RatioInterval.overlap_congr (J := ⟨(zero.sub M), (zero.add M)⟩)
        (J' := RatioInterval.ball M) (RatioInterval.same_refl _)
        (And.intro (prove rationalRing rationalRingLaws (.cons M (Variables.nil rationalRing))
            (.sub .zero e0) (.neg e0) rfl) (prove rationalRing rationalRingLaws (.cons M
            (Variables.nil rationalRing)) (.add .zero e0) e0 rfl)) (b k)))
    (fun b => near_zero_of_overlap (F.convergent_value h) (F.overlap_real h) b)

/-! ### The Taylor formula -/

private theorem approximates_power (h : FiniteRatio) (k : Nat) :
    Approximates (fun _ => ratios.pow h k) (fun _ => intervalPow (point h) k) :=
  Nat.rec (motive := fun k => Approximates (fun _ => ratios.pow h k)
      (fun _ => intervalPow (point h) k))
    (Approximates.const one) (fun _ ih => (Approximates.const h).mul ih) k

private theorem approximates_term (F : Nat → StreamExtension D) (k : Nat)
    (h : Inside (point x) D) :
    Approximates (fun m => (natDiv Nat.one (factorial k)).mul ((F k).value x m).lower)
      (fun m => (divided F k).value x m) :=
  (Approximates.const (natDiv Nat.one (factorial k))).mul ((F k).approximates_value h)

private theorem approximates_constant (h : FiniteRatio) :
    Approximates (fun _ => h) (ofRatio h).val := Approximates.const h

private theorem first_terms (F : Nat → StreamExtension D) (h : FiniteRatio)
    (hx : Inside (point x) D) :
    Approximates (fun n => ((F Nat.zero).value x n).lower.add (((F Nat.one).value x n).lower.mul h))
      (ring.add ((F Nat.zero).real hx) (ring.mul ((F Nat.one).real hx) (ofRatio h))).val :=
  approximates_add ((F Nat.zero).approximates_real hx)
    (approximates_mul ((F Nat.one).approximates_real hx) (approximates_constant h))

/-- **Taylor formula of first order for real values.** If `F 1` is the derivative of `F 0` and `F 2`
the derivative of `F 1`, and the absolute value of `F 2` is at most `M` between `x` and `x + h`,
then `F 0 (x + h)` differs from `F 0 (x) + F 1 (x) h` by at most `M h² / 2`. -/
theorem Successive.near_line {F : Nat → StreamExtension D} (c : Successive F Nat.one.succ D)
    {h : FiniteRatio} (hx : Inside (point x) D) (hh : Inside (point (x.add h)) D) {M : FiniteRatio}
    (hM : Le zero M)
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → ∀ i, RatioInterval.Overlap ((F Nat.one.succ).value y i)
      (RatioInterval.ball M)) :
    Near (ring.sub ((F Nat.zero).real hh) (ring.add ((F Nat.zero).real hx) (ring.mul
        ((F Nat.one).real hx) (ofRatio h)))) zero
      (((natDiv Nat.one 2).mul M).mul (h.mul h)) :=
  let t (k : Nat) := natDiv Nat.one (factorial k)
  have real := approximates_add ((F Nat.zero).approximates_real hh)
    (approximates_neg (first_terms F h hx))
  have error := (approximates_term F Nat.zero hh).add ((((Approximates.const zero).add
    ((approximates_term F Nat.zero hx).mul (approximates_power h Nat.zero))).add
    ((approximates_term F Nat.one hx).mul (approximates_power h Nat.one))).neg)
  have unit : Equivalent (t Nat.zero) one := rfl
  have unit' : Equivalent (t Nat.one) one := rfl
  have same (v a b t₀ t₁ : FiniteRatio) (e : Equivalent t₀ one) (f : Equivalent t₁ one) :
      Equivalent (v.add (a.add (b.mul h)).neg)
        ((t₀.mul v).add ((zero.add ((t₀.mul a).mul one)).add ((t₁.mul b).mul (h.mul one))).neg) :=
    eqv_of_certificate (add_congr (mul_congr (equivalent_symm e) (equivalent_refl (v.sub a)))
        (mul_congr (equivalent_symm f) (equivalent_refl (b.mul h).neg))) (prove rationalRing
        rationalRingLaws (.cons v (.cons a (.cons b (.cons h (.cons t₀ (.cons t₁ (Variables.nil
        rationalRing))))))) (.add (.add e0 (.neg (.add e1 (.mul e2 e3)))) (.add (.mul e4 (.sub e0
        e1)) (.mul e5 (.neg (.mul e2 e3))))) (.add (.add (.mul e4 e0) (.neg (.add (.add .zero
        (.mul (.mul e4 e1) .one)) (.mul (.mul e5 e2) (.mul e3 .one))))) (.add (.mul .one (.sub e0
        e1)) (.mul .one (.neg (.mul e2 e3))))) rfl)
  have size : Equivalent (ratios.pow h Nat.one.succ).abs (h.mul h) :=
    equivalent_trans (FiniteRatio.abs_congr (prove rationalRing rationalRingLaws (.cons h
        (Variables.nil rationalRing)) (.mul e0 (.mul e0 .one)) (.mul e0 e0) rfl))
      (FiniteRatio.abs_of_nonneg (GridScheme.square_nonneg h))
  (near_zero_of_overlap (convergent_taylorError (divided F) Nat.one.succ hx hh)
    (real.overlap error (N := Nat.zero) (fun _ _ => same _ _ _ _ _ unit unit'))
    (c.taylorError_ball Nat.one.succ (inside_refl D) hx hh hM g)).same (equivalent_refl zero)
    (equivalent_trans (mul_congr (mul_congr size (equivalent_refl _)) (equivalent_refl M))
      (prove rationalRing rationalRingLaws (.cons h (.cons (t Nat.one.succ) (.cons M (Variables.nil
          rationalRing)))) (.mul (.mul (.mul e0 e0) e1) e2) (.mul (.mul e1 e2) (.mul e0 e0)) rfl))

/-- **Taylor formula of third order for real values.** If each of `F 0, …, F 4` is the derivative of
the one before and the absolute value of `F 4` is at most `M` between `x` and `x + h`, then
`F 0 (x + h)` differs from the cubic in `h` with the coefficients `F 0 (x)`, `F 1 (x)`,
`F 2 (x) / 2` and `F 3 (x) / 6` by at most `M h⁴ / 24`. -/
theorem Successive.taylorNear {F : Nat → StreamExtension D} (c : Successive F 4 D)
    {h : FiniteRatio} (hx : Inside (point x) D) (hh : Inside (point (x.add h)) D) {M : FiniteRatio}
    (hM : Le zero M)
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → ∀ i, RatioInterval.Overlap ((F 4).value y i)
      (RatioInterval.ball M)) :
    GridScheme.TaylorNear h (((natDiv Nat.one 24).mul M).mul (((h.mul h).mul h).mul h))
        ((F Nat.zero).real hx)
      ((F Nat.one).real hx) (ring.mul ((F 2).real hx) (ofRatio (natDiv Nat.one 2)))
      (ring.mul ((F 3).real hx) (ofRatio (natDiv Nat.one 6))) ((F Nat.zero).real hh) :=
  let t (k : Nat) := natDiv Nat.one (factorial k)
  have higher (k : Nat) (s p : FiniteRatio) :=
    approximates_mul (approximates_mul ((F k).approximates_real hx) (approximates_constant s))
      (approximates_constant p)
  have real := approximates_add ((F Nat.zero).approximates_real hh)
    (approximates_neg (approximates_add (approximates_add (first_terms F h hx)
      (higher 2 (natDiv Nat.one 2) (h.mul h))) (higher 3 (natDiv Nat.one 6) ((h.mul h).mul h))))
  have term (k : Nat) := (approximates_term F k hx).mul (approximates_power h k)
  have error := (approximates_term F Nat.zero hh).add
    (((((Approximates.const zero).add (term Nat.zero)).add (term Nat.one)).add (term 2)).add
      (term 3)).neg
  have unit : Equivalent (t Nat.zero) one := rfl
  have unit' : Equivalent (t Nat.one) one := rfl
  have same (v a b c d t₀ t₁ t₂ t₃ : FiniteRatio) (e : Equivalent t₀ one)
      (f : Equivalent t₁ one) :
      Equivalent (v.add (((a.add (b.mul h)).add ((c.mul t₂).mul (h.mul h))).add ((d.mul t₃).mul
          ((h.mul h).mul h))).neg)
        ((t₀.mul v).add ((((zero.add ((t₀.mul a).mul one)).add ((t₁.mul b).mul (h.mul one))).add
            ((t₂.mul c).mul (h.mul (h.mul one)))).add ((t₃.mul d).mul (h.mul (h.mul (h.mul
            one))))).neg) :=
    eqv_of_certificate (add_congr (mul_congr (equivalent_symm e) (equivalent_refl (v.sub a)))
        (mul_congr (equivalent_symm f) (equivalent_refl (b.mul h).neg))) (prove rationalRing
        rationalRingLaws (.cons v (.cons a (.cons b (.cons h (.cons c (.cons t₂ (.cons d (.cons t₃
        (.cons t₀ (.cons t₁ (Variables.nil rationalRing))))))))))) (.add (.add e0
        (.neg (.add (.add (.add e1 (.mul e2 e3)) (.mul (.mul e4 e5) (.mul e3 e3))) (.mul (.mul e6
        e7) (.mul (.mul e3 e3) e3)))))
        (.add (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
        (.sub e0 e1)) (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))) (.neg (.mul e2 e3)))))
        (.add (.add (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero))))))))) e0) (.neg (.add (.add (.add (.add .zero
        (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) e1)
        .one)) (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))) e2) (.mul e3 .one))) (.mul (.mul e5 e4) (.mul e3 (.mul e3 .one))))
        (.mul (.mul e7 e6) (.mul e3 (.mul e3 (.mul e3 .one))))))) (.add (.mul .one (.sub e0 e1))
        (.mul .one (.neg (.mul e2 e3))))) rfl)
  have size : Equivalent (ratios.pow h 4).abs (((h.mul h).mul h).mul h) :=
    equivalent_trans (FiniteRatio.abs_congr (prove rationalRing rationalRingLaws (.cons h
        (Variables.nil rationalRing)) (.mul e0 (.mul e0 (.mul e0 (.mul e0 .one)))) (.mul (.mul e0
        e0) (.mul e0 e0)) rfl))
      (equivalent_trans (FiniteRatio.abs_of_nonneg (GridScheme.square_nonneg (h.mul h)))
        (prove rationalRing rationalRingLaws (.cons h (Variables.nil rationalRing)) (.mul (.mul e0
            e0) (.mul e0 e0)) (.mul (.mul (.mul e0 e0) e0) e0) rfl))
  (near_zero_of_overlap (convergent_taylorError (divided F) 4 hx hh)
    (real.overlap error (N := Nat.zero) (fun _ _ => same _ _ _ _ _ _ _ _ _ unit unit'))
    (c.taylorError_ball 4 (inside_refl D) hx hh hM g)).same (equivalent_refl zero)
    (equivalent_trans (mul_congr (mul_congr size (equivalent_refl _)) (equivalent_refl M))
      (prove rationalRing rationalRingLaws (.cons h (.cons (t 4) (.cons M (Variables.nil
          rationalRing)))) (.mul (.mul (.mul (.mul (.mul e0 e0) e0) e0) e1) e2) (.mul (.mul e1 e2)
          (.mul (.mul (.mul e0 e0) e0) e0)) rfl))

end Omega.Integral.StreamExtension

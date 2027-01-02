/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Range
public import OmegaMath.Calculus.Functions.Elementary.Agreement
public import OmegaMath.Calculus.Functions.Elementary.Range
public import OmegaMath.Calculus.Functions.Exponential.Properties
public import OmegaMath.Calculus.Functions.Logarithm.Basic

/-!
Omega original.

The exponential function and the logarithm are inverse to each other. Both laws hold for arguments
that are sequences of intervals, for all domains: if `y` overlaps `log(x)`, then `exp(y)` overlaps
`x`, and if `y` overlaps `exp(x)`, then `log(y)` overlaps `x`. Hence `y` overlaps `log(x)` exactly
when `x` overlaps `exp(y)`.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral.StreamExtension

open RatioInterval (Inside Ordered Overlap point inside_trans inside_refl)
open RatioInterval.Sequence (Convergent Nested overlap_mono left_inside overlap_trans_of_convergent)

/-- If the values of `F` lie in `E` and the sequence `y` overlaps the value of `F` at the argument
`x`, then `y` still overlaps this value after its intervals have been cut off at the endpoints of
`E`. -/
theorem overlap_confineInterval {D E K : RatioInterval} (F : StreamExtension D) (hK : Inside K D)
    (oE : Ordered E) (s : F.StaysIn K E) {x y : Nat → RatioInterval} (cx : Convergent x)
    (hx : ∀ n, Inside (x n) K) (ny : Nested y)
    (e : RatioInterval.Sequence.Overlap y (F.along x)) :
    RatioInterval.Sequence.Overlap y (fun n => confineInterval E (F.along x n)) :=
  have hD : ∀ n, Inside (x n) D := fun n => inside_trans (hx n) hK
  have cJ := F.convergent_along cx hD
  have meets : ∀ n, Overlap (F.along x n) E := fun n =>
    have hp := left_inside (cx.ordered n)
    overlap_mono (s _ (inside_trans hp (hx n)) n)
      ((F.map n).inside _ (x n) (RatioInterval.ordered_point _) hp (hD n)) (inside_refl _)
  overlap_trans_of_convergent ny cJ
    (fun k m l => confineInterval_mono E (cJ.nested k m l)) e
    (fun n => RatioInterval.overlap_symm (RatioInterval.overlap_of_inside
      (ordered_confineInterval E (cJ.ordered n)) (inside_refl _)
      ((confineInterval_inside_self_iff oE).mpr (meets n))))

/-- If the values of `F` lie in `E`, every value of `F` is given by a convergent sequence of
intervals inside `E`. -/
theorem exists_inside_of_staysIn {D E K : RatioInterval} (F : StreamExtension D)
    (hK : Inside K D) (oE : Ordered E) (s : F.StaysIn K E) {x : Nat → RatioInterval}
    (cx : Convergent x) (hx : ∀ n, Inside (x n) K) : Exists fun z : Nat → RatioInterval =>
      And (Convergent z) (And (∀ n, Inside (z n) E)
        (RatioInterval.Sequence.Overlap z (F.along x))) :=
  have cJ := F.convergent_along cx (fun n => inside_trans (hx n) hK)
  Exists.intro (fun n => confineInterval E (F.along x n)) (And.intro
    (Convergent.mk (fun n => ordered_confineInterval E (cJ.ordered n))
      (fun k m l => confineInterval_mono E (cJ.nested k m l))
      (fun ε hε => (cJ.shrinks ε hε).elim (fun m hm => Exists.intro m
        (FiniteRatio.le_trans (width_confineInterval_le E (cJ.ordered m)) hm))))
    (And.intro (fun _ => confineInterval_inside oE _) (RatioInterval.Sequence.overlap_symm
      (F.overlap_confineInterval hK oE s cx hx cJ.nested
        (RatioInterval.Sequence.overlap_self_iff.mpr cJ.ordered)))))

end Omega.Integral.StreamExtension

namespace Omega.Logarithm

open Omega.Polynomial (Expr Variables prove proveOf₂ e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap AvoidsZero point inside_trans inside_refl)
open RatioInterval.Sequence (Convergent Nested overlap_mono const overlap_trans_of_convergent)
open Integral (StreamExtension)
open PowerSeries (exp)

variable {D E : RatioInterval}

/-! ### The exponential function of the logarithm -/

/-- The composition of the exponential function after the logarithm, on the span of `D`. -/
def expLog (D : RatioInterval) (h : Lt zero D.lower) : StreamExtension (span D) :=
  (exp ((logSpan D h).range Nat.zero)).compose (logSpan D h)
    ((logSpan D h).ordered_range Nat.zero)

/-- On the span of `D` the exponential function of the logarithm agrees with the identity. -/
theorem expLog_agree (h : Lt zero D.lower) :
    (expLog D h).Agree (StreamExtension.identity (span D)) (span D) := fun x hx =>
  let L := logSpan D h
  let E := L.range Nat.zero
  let H := expLog D h
  let r := StreamExtension.reciprocal (span D) (avoidsZero_span h)
  have h1 : Inside (point one) (span D) := one_inside_span D
  have stay : L.StaysIn (span D) E := L.staysIn_range Nat.zero (ordered_span D)
  have slope : (H.mul r).Primitive H.value (span D) :=
    (PowerSeries.primitive_exp E E).compose (primitive_logSpan h) (inside_refl _) stay
      (L.ordered_range Nat.zero)
  have derivative := slope.mul (inside_refl _)
    (StreamExtension.primitive_reciprocal (avoidsZero_span h))
  have vanish : ∀ t, Inside (point t) (span D) → ∀ n,
      Mem zero ((((H.mul r).mul r).add (H.mul (r.mul r).neg)).value t n) := fun t _ n =>
    let p := (H.value t n).lower
    let q := (r.value t n).lower
    have hp : Mem p (H.value t n) := RatioInterval.mem_lower _
    have hq : Mem q (r.value t n) := RatioInterval.mem_lower _
    RatioInterval.mem_congr
      (prove rationalRing rationalRingLaws (.cons p (.cons q (.nil rationalRing)))
        (.add (.mul (.mul e0 e1) e1) (.mul e0 (.neg (.mul e1 e1)))) .zero rfl)
      (RatioInterval.mem_add_of_ordered (RatioInterval.ordered_mul _ _)
        (RatioInterval.ordered_mul _ _)
        (RatioInterval.mem_mul (RatioInterval.mem_mul hp hq) hq)
        (RatioInterval.mem_mul hp (RatioInterval.mem_neg_iff.mpr (RatioInterval.mem_mul hq hq))))
  have c1 := L.convergent_value h1
  have zeros : RatioInterval.Sequence.Overlap (L.value one) (const zero) := fun n =>
    (RatioInterval.mem_iff_of_ordered (c1.ordered n)).mp (zero_mem_logSpan_one h n)
  have zeroE : Inside (point zero) E :=
    have o := overlap_trans_of_convergent (K := fun _ => E)
      (RatioInterval.Sequence.convergent_const zero).nested c1 (fun _ _ _ => inside_refl _)
      (RatioInterval.Sequence.overlap_symm zeros) (stay one h1) Nat.zero
    And.intro o.right o.left
  have cz := (exp E).convergent_value zeroE
  have start : RatioInterval.Sequence.Overlap (H.value one) (const one) :=
    overlap_trans_of_convergent (H.nested_value h1) cz
      (RatioInterval.Sequence.convergent_const one).nested
      ((exp E).overlap_compose L (L.ordered_range Nat.zero) (inside_refl _) stay h1
        (RatioInterval.Sequence.convergent_const zero) (fun _ => zeroE) zeros)
      (fun n => (RatioInterval.mem_iff_of_ordered (cz.ordered n)).mp
        (PowerSeries.one_mem_exp_zero zeroE n))
  have cW := (H.mul r).convergent_value hx
  have unit := PowerSeries.overlap_of_constant derivative vanish h1 hx
    (RatioInterval.Sequence.convergent_const one).nested cW.nested
    (fun n => RatioInterval.overlap_of_mem (RatioInterval.ordered_point one)
      ((H.mul r).ordered_value h1 n) (RatioInterval.mem_point one)
      (RatioInterval.mem_congr (x := one.mul one) (equivalent_refl _) (RatioInterval.mem_mul
        ((RatioInterval.mem_iff_of_ordered (H.ordered_value h1 n)).mpr (start n))
        (RatioInterval.mem_point_iff.mpr (equivalent_refl one)))))
    (RatioInterval.Sequence.overlap_self_iff.mpr cW.ordered)
  fun n => ((RatioInterval.mul_range _ _ one).mp (RatioInterval.overlap_symm (unit n))).elim
    fun u hu => hu.elim fun v hv =>
      have hv' : Equivalent v x.inv := RatioInterval.mem_point_iff.mp hv.right.left
      have px : Lt zero x := FiniteRatio.lt_of_lt_of_le (span_pos h) hx.left
      have same : Equivalent u x := proveOf₂ rationalRingLaws
        (.cons u (.cons x (.cons x.inv (.nil rationalRing)))) e0 e1 e0 .one (e1.mul e2)
        e1 (e0.mul e2) .one
        (equivalent_symm (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos px)))
        (equivalent_symm (equivalent_trans hv.right.right
          (FiniteRatio.mul_congr (equivalent_refl u) hv'))) rfl
      (RatioInterval.mem_iff_of_ordered (H.ordered_value hx n)).mp
        (RatioInterval.mem_congr same hv.left)

/-- `exp(log(x)) = x`, for arguments given by sequences of intervals and for all domains: if `y`
overlaps `log(x)`, then `exp(y)` overlaps `x`. -/
theorem exp_log (h : Lt zero D.lower) {x y : Nat → RatioInterval} (cx : Convergent x)
    (hx : ∀ n, Inside (x n) D) (oy : RatioInterval.Sequence.Ordered y) (ny : Nested y)
    (hy : ∀ n, Inside (y n) E) (e : RatioInterval.Sequence.Overlap y ((log D h).along x)) :
    RatioInterval.Sequence.Overlap ((exp E).along y) x :=
  let L := logSpan D h
  have hs : ∀ n, Inside (x n) (span D) := fun n => inside_trans (hx n) (inside_span D)
  have near := L.overlap_confineInterval (inside_refl _) (L.ordered_range Nat.zero (ordered_span D))
    (L.staysIn_range Nat.zero (ordered_span D)) cx hs ny e
  overlap_trans_of_convergent ((exp E).nested_along oy ny hy)
    ((expLog D h).convergent_along cx hs) cx.nested
    (fun n => PowerSeries.overlap_exp E (L.range Nat.zero) (near n) n)
    ((expLog D h).overlap_along (StreamExtension.identity (span D)) (expLog_agree h) cx.ordered
      cx.ordered hs hs (RatioInterval.Sequence.overlap_self_iff.mpr cx.ordered))

/-- `exp(log(x)) = x` at a rational number `x > 0`: if the values of `log(x)` lie in the domain `E`
of the exponential function, the value at `log(x)` contains `x` at every level. -/
theorem exp_log_point (h : Lt zero D.lower) {x : FiniteRatio} (hx : Inside (point x) D)
    (hy : ∀ n, Inside ((log D h).value x n) E) :
    RatioInterval.Sequence.Overlap ((exp E).along ((log D h).value x)) (const x) :=
  have c := (log D h).convergent_value hx
  exp_log h (RatioInterval.Sequence.convergent_const x) (fun _ => hx) c.ordered c.nested hy
    (RatioInterval.Sequence.overlap_self_iff.mpr c.ordered)

/-! ### The logarithm of the exponential function -/

/-- The smallest interval symmetric to zero that contains the endpoints of `D`. -/
def symmetric (D : RatioInterval) : RatioInterval := RatioInterval.ball D.magnitude

/-- The interval `D` lies inside its symmetric interval. -/
theorem inside_symmetric (D : RatioInterval) : Inside D (symmetric D) :=
  RatioInterval.inside_ball (FiniteRatio.le_refl _)

/-- The symmetric interval contains zero. -/
theorem zero_inside_symmetric (D : RatioInterval) : Inside (point zero) (symmetric D) :=
  And.intro (FiniteRatio.neg_nonpos (RatioInterval.magnitude_nonneg D))
    (RatioInterval.magnitude_nonneg D)

/-- The symmetric interval contains `-t` with every `t`. -/
theorem neg_inside_symmetric {D : RatioInterval} {t : FiniteRatio}
    (h : Inside (point t) (symmetric D)) : Inside (point t.neg) (symmetric D) :=
  And.intro (FiniteRatio.neg_le_neg h.right)
    (FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.neg_neg _)
      (FiniteRatio.neg_le_neg h.left))

/-- An upper bound of the exponential function on `D` and on its reflection. -/
def expBound (D : RatioInterval) : FiniteRatio := (exp (symmetric D)).bound

/-- An interval of positive numbers that contains the values of the exponential function on `D`. -/
def expRange (D : RatioInterval) : RatioInterval := ⟨(expBound D).inv, expBound D⟩

/-- The bound of the exponential function is at least one. -/
theorem one_le_expBound (D : RatioInterval) : Le one (expBound D) :=
  have h0 := zero_inside_symmetric D
  FiniteRatio.le_trans (FiniteRatio.le_trans (FiniteRatio.le_abs_self one)
    (RatioInterval.abs_le_magnitude (PowerSeries.one_mem_exp_zero h0 Nat.zero)))
    ((exp (symmetric D)).magnitude_le_bound (RatioInterval.ordered_point zero) h0 Nat.zero)

/-- The bound of the exponential function is positive. -/
theorem expBound_pos (D : RatioInterval) : Lt zero (expBound D) :=
  FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one (one_le_expBound D)

/-- The interval for the values of the exponential function has a positive lower end. -/
theorem expRange_pos (D : RatioInterval) : Lt zero (expRange D).lower :=
  FiniteRatio.inv_pos_iff.mpr (expBound_pos D)

private theorem expBound_inv_le {D : RatioInterval} {u : FiniteRatio}
    (h : Le one ((expBound D).mul u)) : Le (expBound D).inv u :=
  FiniteRatio.le_of_mul_le_mul_left (expBound_pos D) (FiniteRatio.le_trans
    (FiniteRatio.le_of_equivalent (FiniteRatio.mul_inv_cancel_of_ne
      (FiniteRatio.ne_zero_of_pos (expBound_pos D)))) h)

/-- The number one lies in the interval for the values of the exponential function. -/
theorem one_inside_expRange (D : RatioInterval) : Inside (point one) (expRange D) :=
  And.intro (expBound_inv_le (FiniteRatio.le_trans (one_le_expBound D)
    (FiniteRatio.ge_of_equivalent (rationalRingLaws.mul_one _)))) (one_le_expBound D)

/-- The interval for the values of the exponential function is ordered. -/
theorem ordered_expRange (D : RatioInterval) : Ordered (expRange D) :=
  FiniteRatio.le_trans (one_inside_expRange D).left (one_inside_expRange D).right

private theorem le_expBound {D : RatioInterval} {s w : FiniteRatio} {m : Nat}
    (hs : Inside (point s) (symmetric D)) (hw : Mem w ((exp (symmetric D)).value s m)) :
    Le w (expBound D) :=
  FiniteRatio.le_trans (FiniteRatio.le_abs_self w) (FiniteRatio.le_trans
    (RatioInterval.abs_le_magnitude hw)
    ((exp (symmetric D)).magnitude_le_bound (RatioInterval.ordered_point s) hs m))

private theorem exp_meets_range {D : RatioInterval} {t : FiniteRatio}
    (ht : Inside (point t) (symmetric D)) (m : Nat)
    (l : Nat.le (PowerSeries.expLevel (symmetric D) t) m) :
    Overlap ((exp (symmetric D)).value t m) (expRange D) :=
  have hs := neg_inside_symmetric ht
  have o := (exp (symmetric D)).ordered_value ht m
  ((RatioInterval.mul_range _ _ one).mp (RatioInterval.overlap_symm
    (PowerSeries.exp_mul_exp_neg ht hs m))).elim fun u hu => hu.elim fun v hv =>
      have hu' := (RatioInterval.mem_iff_of_ordered o).mp hv.left
      have pu : Lt zero u := FiniteRatio.lt_of_lt_of_le (PowerSeries.exp_pos ht).left
        (FiniteRatio.le_trans ((PowerSeries.exp_pos ht).right m l) hu'.left)
      have low : Le one ((expBound D).mul u) := FiniteRatio.le_trans
        (FiniteRatio.le_of_equivalent (equivalent_trans hv.right.right (FiniteRatio.mul_comm u v)))
        (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.le_of_lt pu)
          (le_expBound hs hv.right.left))
      RatioInterval.overlap_of_inside (RatioInterval.ordered_point u) hu'
        (And.intro (expBound_inv_le low) (le_expBound ht hv.left))

/-- The values of the exponential function on `D` lie in an interval of positive numbers. -/
theorem exp_staysIn (D : RatioInterval) :
    (exp (symmetric D)).StaysIn (symmetric D) (expRange D) := fun t ht n =>
  overlap_mono (exp_meets_range ht (n.add (PowerSeries.expLevel (symmetric D) t))
      (Nat.le_add_left _ n))
    ((exp (symmetric D)).nested_value ht n _ (Nat.le_add_right n _)) (inside_refl _)

/-- The composition of the logarithm after the exponential function, on an interval symmetric to
zero that contains `D`. -/
def logExp (D : RatioInterval) : StreamExtension (symmetric D) :=
  (log (expRange D) (expRange_pos D)).compose (exp (symmetric D)) (fun _ => ordered_expRange D)

/-- The logarithm of the exponential function agrees with the identity. -/
theorem logExp_agree (D : RatioInterval) :
    (logExp D).Agree (StreamExtension.identity (symmetric D)) (symmetric D) := fun _ hx =>
  let A := symmetric D
  let P := expRange D
  let G := logExp D
  have o := ordered_expRange D
  have a : AvoidsZero P := avoidsZero_of_pos (expRange_pos D) o
  have h0 := zero_inside_symmetric D
  have i : Inside A A := inside_refl _
  have stay := exp_staysIn D
  have slope : (((StreamExtension.reciprocal P a).compose (exp A) (fun _ => o)).mul
      (exp A)).Primitive G.value A :=
    (primitive_log (expRange_pos D) a).compose (PowerSeries.primitive_exp A A) i stay (fun _ => o)
  have unit : (((StreamExtension.reciprocal P a).compose (exp A) (fun _ => o)).mul (exp A)).Agree
      (StreamExtension.constant A one) A := fun _ ht n =>
    RatioInterval.overlap_of_mem (RatioInterval.ordered_mul _ _) (RatioInterval.ordered_point one)
      (RatioInterval.mem_of_same (RatioInterval.mul_comm _ _)
        ((exp A).mul_reciprocalOf o a i stay ht n)) (RatioInterval.mem_point one)
  have conv : ∀ t, Inside (point t) A → Convergent (G.value t) := fun _ ht =>
    G.convergent_value ht
  have c1 := (log P (expRange_pos D)).convergent_value (one_inside_expRange D)
  have c0 := (exp A).convergent_value h0
  have start : RatioInterval.Sequence.Overlap (G.value zero) (const zero) :=
    overlap_trans_of_convergent (G.nested_value h0) c1
      (RatioInterval.Sequence.convergent_const zero).nested
      ((log P (expRange_pos D)).overlap_compose (exp A) (fun _ => o) i stay h0
        (RatioInterval.Sequence.convergent_const one) (fun _ => one_inside_expRange D)
        (fun n => (RatioInterval.mem_iff_of_ordered (c0.ordered n)).mp
          (PowerSeries.one_mem_exp_zero h0 n)))
      (fun n => (RatioInterval.mem_iff_of_ordered (c1.ordered n)).mp
        (zero_mem_log_one (expRange_pos D) n))
  StreamExtension.Primitive.determined i conv
    (fun t _ => RatioInterval.Sequence.convergent_const t)
    (slope.of_agree i i conv unit) (StreamExtension.primitive_identity A) h0 hx start

/-- `log(exp(x)) = x`, for arguments given by sequences of intervals and for all domains: if `y`
overlaps `exp(x)`, then `log(y)` overlaps `x`. -/
theorem log_exp (h : Lt zero E.lower) {x y : Nat → RatioInterval} (cx : Convergent x)
    (hx : ∀ n, Inside (x n) D) (oy : RatioInterval.Sequence.Ordered y) (ny : Nested y)
    (hy : ∀ n, Inside (y n) E) (e : RatioInterval.Sequence.Overlap y ((exp D).along x)) :
    RatioInterval.Sequence.Overlap ((log E h).along y) x :=
  let A := symmetric D
  have i : Inside A A := inside_refl _
  have hs : ∀ n, Inside (x n) A := fun n => inside_trans (hx n) (inside_symmetric D)
  have same : RatioInterval.Sequence.Overlap y ((exp A).along x) :=
    overlap_trans_of_convergent ny ((exp D).convergent_along cx hx)
      ((exp A).convergent_along cx hs).nested e
      (fun n => PowerSeries.overlap_exp D A ((RatioInterval.overlap_self_iff _).mpr (cx.ordered n))
        n)
  have near := (exp A).overlap_confineInterval i (ordered_expRange D) (exp_staysIn D) cx hs ny same
  overlap_trans_of_convergent ((log E h).nested_along oy ny hy)
    ((logExp D).convergent_along cx hs) cx.nested
    (fun n => overlap_log h (expRange_pos D) (oy n)
      (Integral.ordered_confineInterval _ ((exp A).ordered_along cx.ordered hs n)) (hy n)
      (Integral.confineInterval_inside (ordered_expRange D) _) (near n) n n)
    ((logExp D).overlap_along (StreamExtension.identity A) (logExp_agree D) cx.ordered cx.ordered
      hs hs (RatioInterval.Sequence.overlap_self_iff.mpr cx.ordered))

/-- `log(exp(x)) = x` at a rational number `x`, read from an order `N` on: if the interval of order
`N` for `exp(x)` lies in the domain `E` of the logarithm, then the logarithms of the intervals from
this order on contain `x`. The first intervals for `exp(x)` can reach below zero, so the logarithm
need not have a value at them. -/
theorem log_exp_from (h : Lt zero E.lower) {x : FiniteRatio} (hx : Inside (point x) D) {N : Nat}
    (hy : Inside ((exp D).value x N) E) :
    RatioInterval.Sequence.Overlap ((log E h).along (fun n => (exp D).value x (n.add N)))
      (const x) :=
  have c := (exp D).convergent_value hx
  have t : Convergent (fun n : Nat => (exp D).value x (n.add N)) :=
    c.sample (RatioInterval.Sequence.shift_monotone N) (fun n => Nat.le_add_right n N)
  log_exp h (RatioInterval.Sequence.convergent_const x) (fun _ => hx) t.ordered t.nested
    (fun n => inside_trans (c.nested N (n.add N) (Nat.le_add_left N n)) hy)
    (fun n => RatioInterval.overlap_of_inside (t.ordered n) (inside_refl _)
      (c.nested n (n.add N) (Nat.le_add_right n N)))

/-- An interval of positive numbers around `exp(x)`, for a rational number `x`. -/
def expInterval (D : RatioInterval) (x : FiniteRatio) : RatioInterval :=
  ⟨PowerSeries.expFloor x, ((exp D).value x (PowerSeries.expLevel D x)).upper⟩

/-- The interval around `exp(x)` has a positive lower end. -/
theorem expInterval_pos {x : FiniteRatio} (hx : Inside (point x) D) :
    Lt zero (expInterval D x).lower := (PowerSeries.exp_pos hx).left

/-- For every rational number `x` the intervals for `exp(x)` lie in an interval of positive numbers
from a computed order on. -/
theorem exp_inside_expInterval {x : FiniteRatio} (hx : Inside (point x) D) {n : Nat}
    (hn : Nat.le (PowerSeries.expLevel D x) n) :
    Inside ((exp D).value x n) (expInterval D x) :=
  And.intro ((PowerSeries.exp_pos hx).right n hn) ((exp D).nested_value hx _ n hn).right

/-- `log(exp(x)) = x` for every rational number `x`, without a further condition: the logarithms of
the intervals for `exp(x)` contain `x`, from the computed order on. -/
theorem log_exp_point {x : FiniteRatio} (hx : Inside (point x) D) :
    RatioInterval.Sequence.Overlap ((log (expInterval D x) (expInterval_pos hx)).along
      (fun n => (exp D).value x (n.add (PowerSeries.expLevel D x)))) (const x) :=
  log_exp_from (expInterval_pos hx) hx (exp_inside_expInterval hx (Nat.le_refl _))

/-! ### Consequences -/

/-- Every convergent sequence of positive numbers is the exponential function of a convergent
sequence, which is its logarithm. -/
theorem exists_exp_eq (h : Lt zero D.lower) {x : Nat → RatioInterval} (cx : Convergent x)
    (hx : ∀ n, Inside (x n) D) : Exists fun E : RatioInterval =>
      Exists fun z : Nat → RatioInterval => And (Convergent z) (And (∀ n, Inside (z n) E)
        (And (RatioInterval.Sequence.Overlap z ((log D h).along x))
          (RatioInterval.Sequence.Overlap ((exp E).along z) x))) :=
  let L := logSpan D h
  have o := ordered_span D
  have hs : ∀ n, Inside (x n) (span D) := fun n => inside_trans (hx n) (inside_span D)
  (L.exists_inside_of_staysIn (inside_refl _) (L.ordered_range Nat.zero o)
    (L.staysIn_range Nat.zero o) cx hs).elim fun z hz =>
      Exists.intro _ (Exists.intro z (And.intro hz.left (And.intro hz.right.left
        (And.intro hz.right.right (exp_log h cx hx hz.left.ordered hz.left.nested hz.right.left
          hz.right.right)))))

/-- Every convergent sequence is the logarithm of a convergent sequence of positive numbers, which
is its exponential function. -/
theorem exists_log_eq {x : Nat → RatioInterval} (cx : Convergent x) (hx : ∀ n, Inside (x n) D) :
    Exists fun z : Nat → RatioInterval =>
      And (Convergent z) (And (∀ n, Inside (z n) (expRange D))
        (And (RatioInterval.Sequence.Overlap z ((exp D).along x))
          (RatioInterval.Sequence.Overlap ((log (expRange D) (expRange_pos D)).along z) x))) :=
  let A := symmetric D
  have hs : ∀ n, Inside (x n) A := fun n => inside_trans (hx n) (inside_symmetric D)
  ((exp A).exists_inside_of_staysIn (inside_refl _) (ordered_expRange D) (exp_staysIn D) cx
    hs).elim fun z hz =>
      have e : RatioInterval.Sequence.Overlap z ((exp D).along x) :=
        overlap_trans_of_convergent hz.left.nested ((exp A).convergent_along cx hs)
          ((exp D).convergent_along cx hx).nested hz.right.right (fun n =>
            PowerSeries.overlap_exp A D ((RatioInterval.overlap_self_iff _).mpr (cx.ordered n)) n)
      Exists.intro z (And.intro hz.left (And.intro hz.right.left (And.intro e
        (log_exp (expRange_pos D) cx hx hz.left.ordered hz.left.nested hz.right.left e))))

/-- The logarithm is the inverse function of the exponential function: `y` is the logarithm of `x`
exactly when `x` is the exponential function of `y`, for convergent sequences of intervals. -/
theorem overlap_log_iff_overlap_exp (h : Lt zero D.lower) {x y : Nat → RatioInterval}
    (cx : Convergent x) (cy : Convergent y) (hx : ∀ n, Inside (x n) D)
    (hy : ∀ n, Inside (y n) E) :
    Iff (RatioInterval.Sequence.Overlap y ((log D h).along x))
      (RatioInterval.Sequence.Overlap x ((exp E).along y)) :=
  Iff.intro
    (fun e => RatioInterval.Sequence.overlap_symm (exp_log h cx hx cy.ordered cy.nested hy e))
    (fun e => RatioInterval.Sequence.overlap_symm (log_exp h cy hy cx.ordered cx.nested hx e))

/-- Two convergent sequences of positive numbers overlap exactly when their logarithms do. -/
theorem overlap_log_iff (h : Lt zero D.lower) (k : Lt zero E.lower) {x y : Nat → RatioInterval}
    (cx : Convergent x) (cy : Convergent y) (hx : ∀ n, Inside (x n) D)
    (hy : ∀ n, Inside (y n) E) :
    Iff (RatioInterval.Sequence.Overlap ((log D h).along x) ((log E k).along y))
      (RatioInterval.Sequence.Overlap x y) :=
  Iff.intro
    (fun e => (exists_exp_eq h cx hx).elim fun _ hE => hE.elim fun _ hz =>
      have cz := hz.left
      overlap_trans_of_convergent cx.nested ((exp _).convergent_along cz hz.right.left) cy.nested
        (RatioInterval.Sequence.overlap_symm hz.right.right.right)
        (exp_log k cy hy cz.ordered cz.nested hz.right.left
          (overlap_trans_of_convergent cz.nested ((log D h).convergent_along cx hx)
            ((log E k).convergent_along cy hy).nested hz.right.right.left e)))
    (fun e n => overlap_log h k (cx.ordered n) (cy.ordered n) (hx n) (hy n) (e n) n n)

/-- Two convergent sequences overlap exactly when the values of the exponential function at them
do. -/
theorem overlap_exp_iff {x y : Nat → RatioInterval} (cx : Convergent x) (cy : Convergent y)
    (hx : ∀ n, Inside (x n) D) (hy : ∀ n, Inside (y n) E) :
    Iff (RatioInterval.Sequence.Overlap ((exp D).along x) ((exp E).along y))
      (RatioInterval.Sequence.Overlap x y) :=
  Iff.intro
    (fun e => (exists_log_eq cx hx).elim fun _ hz =>
      have cz := hz.left
      have p := expRange_pos D
      overlap_trans_of_convergent cx.nested ((log _ p).convergent_along cz hz.right.left) cy.nested
        (RatioInterval.Sequence.overlap_symm hz.right.right.right)
        (log_exp p cy hy cz.ordered cz.nested hz.right.left
          (overlap_trans_of_convergent cz.nested ((exp D).convergent_along cx hx)
            ((exp E).convergent_along cy hy).nested hz.right.right.left e)))
    (fun e n => PowerSeries.overlap_exp D E (e n) n)

end Omega.Logarithm

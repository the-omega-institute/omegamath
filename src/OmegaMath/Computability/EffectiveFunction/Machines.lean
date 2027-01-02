/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.EffectiveFunction.Integral
public import OmegaMath.Computability.EffectiveFunction.PowerSeries
public import OmegaMath.Computability.IntervalMachine.Effective

/-!
Omega original.

Interval machines for the values and the integrals of effective functions. Each machine is built
from the machines of the arguments or endpoints and runs them step by step; it reads out the value
`F(x)` or the integral of `F` from `x` to `y`. If the function and the given machines are effective,
so is the new machine. An example is the integral of `exp(-t²)` from `0` to `√2`.
-/

noncomputable section

@[expose] public section

namespace Omega.IntervalMachine

open Computability
open Coding (nat ratio interval)
open FiniteRatio (zero one Le)
open RatioInterval (Inside Ordered point)
open Integral (StreamExtension clamped confineInterval computable_confineInterval)
open Machine (pair post resample ofStream)

variable {S : Type u} {T : Type v} {D : RatioInterval}

/-! ### The machines -/

/-- The machine of the values of `F` along the items of `M`: it applies map `n` of `F` to the item
number `n`. The numbers `n` come from a counting machine. -/
def along (F : StreamExtension D) (M : Machine RatioInterval S) :
    Machine RatioInterval (Prod S Nat) :=
  pair (fun I n => (F.map n).toFun I) M (ofStream (fun n => n))

/-- The machine of the value of `F` at the number given by the machine `M`. It reads the values
along `M` at levels at which their width is at most `2 ^ -k`. -/
def value (F : StreamExtension D) (M : Machine RatioInterval S) :
    Machine RatioInterval (Prod (Prod S Nat) Nat) := resample F.evalLevel (along F M)

/-- The machine of the integral of `F` between the numbers given by the machines `M` and `N`: the
value of the indefinite integral at `N` minus its value at `M`. Endpoints outside the domain are
moved to the nearest point of the domain. -/
def integral (F : StreamExtension D) (M : Machine RatioInterval S)
    (N : Machine RatioInterval T) :
    Machine RatioInterval (Prod (Prod (Prod T Nat) (Prod S Nat)) Nat) :=
  resample F.betweenLevel (pair (fun J I => J.add I.neg)
    (along F.indefinite (post (confineInterval D) N))
    (along F.indefinite (post (confineInterval D) M)))

/-! ### What they read out -/

/-- If `M` reads out `x`, its machine along `F` reads out the values of `F` along `x`. -/
theorem reads_along (F : StreamExtension D) {M : Machine RatioInterval S}
    {x : Nat → RatioInterval} (r : M.Reads x) : (along F M).Reads (F.along x) :=
  Machine.reads_pair (fun I n => (F.map n).toFun I) r (Machine.reads_ofStream _)

private theorem evalLevel_monotone (F : StreamExtension D) :
    RatioInterval.Sequence.Monotone F.evalLevel :=
  RatioInterval.Sequence.sampleLevel_monotone _

/-- **The value.** If `M` reads out the interval sequence `x`, the machine of the value reads out
`F(x)`. -/
theorem reads_value (F : StreamExtension D) {M : Machine RatioInterval S}
    {x : Nat → RatioInterval} (r : M.Reads x) : (value F M).Reads (F.eval x) :=
  Machine.reads_resample (evalLevel_monotone F) (reads_along F r)

/-- If `M` reads out `x`, the machine of the value that first moves the intervals of `M` into `D`
reads out the value of `F` at the point of `D` nearest to `x`. -/
theorem reads_value_confined (F : StreamExtension D) {M : Machine RatioInterval S}
    {x : Nat → RatioInterval} (r : M.Reads x) :
    (value F (post (confineInterval D) M)).Reads (F.eval (clamped D x)) :=
  reads_value F (x := clamped D x) (Machine.reads_post (confineInterval D) r)

/-- **Arguments in any representation.** Let `x` and `y` be interval sequences of the same number,
where the intervals of `y` lie inside `D` and those of `x` may reach outside, for example
`[-2 ^ -(k + 1), 2 ^ -(k + 1)]` for the number `0` of `[0, 1]`. Moving the intervals of `x` into `D`
gives the same value of `F` as `y`. -/
theorem overlap_eval_confined (F : StreamExtension D) {x y : Nat → RatioInterval}
    (cx : RatioInterval.Sequence.IsDyadic x) (cy : RatioInterval.Sequence.IsDyadic y)
    (i : ∀ n, Inside (y n) D) (e : RatioInterval.Sequence.Overlap x y) :
    RatioInterval.Sequence.Overlap (F.eval (clamped D x)) (F.eval y) :=
  have o : Ordered D := FiniteRatio.le_trans (i Nat.zero).left
    (FiniteRatio.le_trans (cy.ordered Nat.zero) (i Nat.zero).right)
  F.overlap_eval F (fun _ j => RatioInterval.Sequence.overlap_self_iff.mpr (F.ordered_value j))
    (Integral.isDyadic_clamped cx) cy (Integral.clamped_inside o x) i
    (fun n => RatioInterval.overlap_congr (RatioInterval.same_refl _)
      (Integral.clamped_same cy.ordered i n) (Integral.overlap_clamped e n))

/-- **The integral.** If `M` and `N` read out the interval sequences `x` and `y`, the machine of the
integral reads out the integral of `F` from `x` to `y`. -/
theorem reads_integral (F : StreamExtension D) {M : Machine RatioInterval S}
    {N : Machine RatioInterval T} {x y : Nat → RatioInterval} (hx : M.Reads x) (hy : N.Reads y) :
    (integral F M N).Reads (F.integralBetween x y) :=
  have first := reads_along F.indefinite (x := clamped D y)
    (Machine.reads_post (confineInterval D) hy)
  have second := reads_along F.indefinite (x := clamped D x)
    (Machine.reads_post (confineInterval D) hx)
  have later : RatioInterval.Sequence.Monotone F.betweenLevel := fun k m l =>
    evalLevel_monotone F.indefinite k.succ m.succ (Nat.succ_le_succ l)
  have both := Machine.reads_resample later
    (Machine.reads_pair (fun J I : RatioInterval => J.add I.neg) first second)
  fun k => both k

/-! ### Effectiveness -/

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {F : StreamExtension D} (hF : F.Effective C)
variable {M : Machine RatioInterval S} {N : Machine RatioInterval T}
include h hF

/-- The machine of the values of an effective function along an effective machine is effective. -/
theorem effective_along (hM : M.Effective C interval) : (along F M).Effective C interval :=
  have i := h.identity (interval.prod nat)
  Machine.effective_pair h (h.compose hF.map (h.prodMk (h.snd i) (h.fst i))) hM
    ((Machine.effective_ofStream_iff h _).mpr (h.identity nat))

private theorem evalLevel_mem : C F.evalLevel :=
  sampleLevel_mem h (h.natMax hF.stage (h.dyadicLevel hF.precision))

/-- **Effective values.** Let `F` be effective on `D` and let the effective interval machine `M`
read out intervals inside `D`. Then the machine of the value is an effective interval machine: it is
effective, and its intervals are ordered, nested and at most `2 ^ -k` wide at step `k`. For
intervals that are not inside `D` see `isEffective_value_confined`. -/
theorem isEffective_value (hM : IsEffective C M) {x : Nat → RatioInterval} (r : M.Reads x)
    (i : ∀ n, Inside (x n) D) : IsEffective C (value F M) :=
  And.intro (Machine.effective_resample h (evalLevel_mem h hF) (effective_along h hF hM.left))
    ((isDyadic_iff_of_reads (reads_value F r)).mpr
      (F.isDyadic_eval ((isDyadic_iff_of_reads r).mp hM.right) i))

/-- **Effective values at every effective number.** Let `F` be effective on `D`, where the endpoints
of `D` are in order, and let `M` be any effective interval machine. The machine of the value that
first moves the intervals of `M` into `D` is an effective interval machine. It reads out the value
of `F` at the point of `D` nearest to the number of `M`; if this number lies in `D`, this is the
value at the number itself (`overlap_eval_confined`). -/
theorem isEffective_value_confined (o : Ordered D) (hM : IsEffective C M) :
    IsEffective C (value F (post (confineInterval D) M)) :=
  hM.right.elim (fun x hx =>
    have r : (post (confineInterval D) M).Reads (clamped D x) :=
      Machine.reads_post (confineInterval D) hx.left
    have part : Computable C interval interval (confineInterval D) :=
      computable_confineInterval h (h.constant interval interval D) (h.identity interval)
    isEffective_value h hF (And.intro (Machine.effective_post h part hM.left)
      ((isDyadic_iff_of_reads r).mpr (Integral.isDyadic_clamped hx.right))) r
        (Integral.clamped_inside o x))

/-- **Effective integrals.** Let `F` be effective on `D`, where the endpoints of `D` are in order,
and let `M` and `N` be effective interval machines. Then the machine of the integral of `F` from the
number of `M` to the number of `N` is an effective interval machine. -/
theorem isEffective_integral (o : Ordered D) (hM : IsEffective C M) (hN : IsEffective C N) :
    IsEffective C (integral F M N) :=
  have G := hF.indefinite h
  have part : Computable C interval interval (confineInterval D) :=
    computable_confineInterval h (h.constant interval interval D) (h.identity interval)
  have i := h.identity (interval.prod interval)
  have both := Machine.effective_pair h (op := fun J I : RatioInterval => J.add I.neg)
    (h.intervalAdd (h.fst i) (h.intervalNeg (h.snd i)))
    (effective_along h G (Machine.effective_post h part hN.left))
    (effective_along h G (Machine.effective_post h part hM.left))
  And.intro (Machine.effective_resample h
      (h.computable_nat_iff.mp (h.apply (evalLevel_mem h G) (h.natSucc (h.identity nat)))) both)
    (hM.right.elim (fun _ hx => hN.right.elim (fun _ hy =>
      (isDyadic_iff_of_reads (reads_integral F hx.left hy.left)).mpr
        (F.isDyadic_integralBetween o hx.right hy.right))))

/-- **Effective integrals between rational numbers.** For `a ≤ b` in the domain of an effective
function there is an effective interval machine that reads out the integral from `a` to `b`. -/
theorem isEffective_integral_rational {a b : FiniteRatio} (l : Le a b) (i : Inside ⟨a, b⟩ D) :
    IsEffective C (ofStream (F.integral a b)) :=
  (isEffective_ofStream_iff h _).mpr
    (And.intro (hF.integral h a b) (F.isDyadic_integral l i))

/-- The value of an effective function at a rational number in its domain is read out by an
effective interval machine. -/
theorem isEffective_value_rational {a : FiniteRatio} (i : Inside (point a) D) :
    IsEffective C (ofStream (F.stream a)) :=
  (isEffective_ofStream_iff h _).mpr (And.intro (hF.stream h a) (F.isDyadic_stream i))

end

/-! ### An example -/

/-- The endpoints `-4` and `0` are in order. -/
theorem ordered_exponents : Ordered ⟨(FiniteRatio.twoPow Nat.one.succ).neg, zero⟩ :=
  FiniteRatio.neg_nonpos (FiniteRatio.le_of_lt (FiniteRatio.twoPow_pos _))

/-- The function `exp(-t²)` on `[0, 2]`. The exponents lie in `[-4, 0]`, the domain on which the
exponential function is taken. -/
def gaussian : StreamExtension ⟨zero, FiniteRatio.twoPow Nat.one⟩ :=
  let t := StreamExtension.identity ⟨zero, FiniteRatio.twoPow Nat.one⟩
  (PowerSeries.exp ⟨(FiniteRatio.twoPow Nat.one.succ).neg, zero⟩).compose (t.mul t).neg
    (fun _ => ordered_exponents)

/-- **An effective integral with an irrational endpoint.** The function `exp(-t²)` on `[0, 2]` is
effective, and its integral from `0` to `√2` is read out by an effective interval machine. All
functions used are in every class closed under recursion, for example primitive recursive. -/
theorem isEffective_gaussian {C : (Nat → Nat) → Prop} (h : RecursionClosed C) :
    let two := FiniteRatio.twoPow Nat.one
    And (gaussian.Effective C) (IsEffective C (integral gaussian
      (ofStream (RatioInterval.Sequence.const zero))
      (ofStream ((SquareRoot.sqrt ⟨zero, two⟩ (FiniteRatio.le_refl zero)).stream two)))) :=
  let two := FiniteRatio.twoPow Nat.one
  have o : Le zero two := FiniteRatio.le_of_lt (FiniteRatio.twoPow_pos _)
  have t := StreamExtension.effective_identity h ⟨zero, two⟩
  have g : gaussian.Effective C :=
    ((t.mul h t).neg h).compose h (PowerSeries.effective_exp h _) (fun _ => ordered_exponents)
  And.intro g (isEffective_integral h g o (isEffective_const h zero)
    (isEffective_value_rational h (StreamExtension.effective_sqrt h ⟨zero, two⟩ _)
      (And.intro o (FiniteRatio.le_refl two))))

end Omega.IntervalMachine

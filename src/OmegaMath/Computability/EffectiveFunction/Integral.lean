/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Calculus.Functions.Logarithm.Basic
public import OmegaMath.Calculus.Integral.Stream.Between
public import OmegaMath.Computability.EffectiveFunction.Elementary

/-!
Omega original.

Values and integrals of effective functions. The value of an effective function at a computable
interval sequence is a computable interval sequence, and so is its integral between rational numbers
or between two computable interval sequences. The indefinite integral of an effective function is an
effective function, in particular the logarithm. The sums over `2 ^ n` pieces are bounded
recursions, and the levels at which they are read are computed from the rate without a search.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open Computability
open Coding (nat ratio interval)
open FiniteRatio (zero one Le Lt)
open RatioInterval (Inside Ordered AvoidsZero point)

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {c : Coding X}
include h

/-! ### Pieces of an interval on codes -/

/-- The pieces of computable length from a computable point on are computable. -/
theorem computable_cell {a ℓ : X → FiniteRatio} {i : X → Nat} (ha : Computable C c ratio a)
    (hℓ : Computable C c ratio ℓ) (hi : Computable C c nat i) :
    Computable C c interval (fun x => cell (a x) (ℓ x) (i x)) :=
  h.intervalMk (h.ratioAdd ha (h.nsmul hℓ hi)) (h.ratioAdd ha (h.nsmul hℓ (h.natSucc hi)))

/-- The length of the `2 ^ n` equal pieces between two computable numbers is computable. -/
theorem computable_pieceLength {a b : X → FiniteRatio} {n : X → Nat}
    (ha : Computable C c ratio a) (hb : Computable C c ratio b) (hn : Computable C c nat n) :
    Computable C c ratio (fun x => pieceLength (a x) (b x) (n x)) :=
  h.ratioMul (h.ratioSub hb ha) (h.dyadic hn)

/-- The portions of a computable interval at the points of a computable interval are
computable. -/
theorem computable_shareInterval {I J : X → RatioInterval} (hI : Computable C c interval I)
    (hJ : Computable C c interval J) :
    Computable C c interval (fun x => share (I x) (J x)) :=
  have l := h.lower hI
  h.intervalMk (h.ratioSub (computable_clamp h hI (h.lower hJ)) l)
    (h.ratioSub (computable_clamp h hI (h.upper hJ)) l)

/-- The sequence of the nearest points of a computable domain to a computable interval sequence is
computable. -/
theorem computable_clamped {D : X → RatioInterval} (hD : Computable C c interval D)
    {x : X → Nat → RatioInterval}
    (hx : Computable C (c.prod nat) interval (fun q => x q.fst q.snd)) :
    Computable C (c.prod nat) interval (fun q => clamped (D q.fst) (x q.fst) q.snd) :=
  have e := h.compose hD (h.fst (h.identity (c.prod nat)))
  h.intervalMk (computable_clamp h e (h.lower hx)) (computable_clamp h e (h.upper hx))

namespace EffectiveFamily

variable {Y : Type v} {d : Coding Y}
variable {D : X → RatioInterval} {F : ∀ x, StreamExtension (D x)} (hF : EffectiveFamily C c F)
variable {p : Y → X} (hp : Computable C d c p)
include hF

/-! ### Values -/

/-- **Values at computable arguments.** If the functions are effective and the arguments are
computable interval sequences, the values are computable interval sequences. -/
theorem eval {x : X → Nat → RatioInterval}
    (hx : Computable C (c.prod nat) interval (fun q => x q.fst q.snd)) :
    Computable C (c.prod nat) interval (fun q => (F q.fst).eval (x q.fst) q.snd) :=
  have i := h.identity (c.prod nat)
  have j := h.identity ((c.prod nat).prod ratio)
  have k := h.fst (h.fst j)
  have n := h.sampleLevel (μ := fun (q : Prod X Nat) ε => Nat.max ((F q.fst).stage ε)
      (FiniteRatio.dyadicLevel ((F q.fst).precision ε)))
    (h.natMax (hF.stageAt h k (h.snd j)) (h.dyadicLevel (hF.precisionAt h k (h.snd j)))) (h.snd i)
  (hF.mapAt h (h.fst i) n (h.compose hx (h.prodMk (h.fst i) n))).congr (fun _ => rfl)

/-- The values at computable rational arguments are computable interval sequences. -/
theorem stream {a : X → FiniteRatio} (ha : Computable C c ratio a) :
    Computable C (c.prod nat) interval (fun q => (F q.fst).stream (a q.fst) q.snd) :=
  have i := h.identity (c.prod nat)
  have j := h.identity ((c.prod nat).prod ratio)
  have n := h.sampleLevel (μ := fun (q : Prod X Nat) => (F q.fst).stage)
    (hF.stageAt h (h.fst (h.fst j)) (h.snd j)) (h.snd i)
  (hF.mapAt h (h.fst i) n (h.point (h.compose ha (h.fst i)))).congr (fun _ => rfl)

/-! ### Integrals between rational numbers -/

include hp

/-- The sums over `2 ^ n` pieces are computable. -/
theorem enclosureAt {a b : Y → FiniteRatio} {n : Y → Nat} (ha : Computable C d ratio a)
    (hb : Computable C d ratio b) (hn : Computable C d nat n) :
    Computable C d interval (fun y => (F (p y)).enclosure (a y) (b y) (n y)) :=
  have i := h.fst (h.identity (d.prod nat))
  have length := h.compose (computable_pieceLength h ha hb hn) i
  have pieces := computable_cell h (h.compose ha i) length (h.snd (h.identity (d.prod nat)))
  have terms := h.intervalMul (h.point length)
    (hF.mapAt h (h.compose hp i) (h.compose hn i) pieces)
  (h.intervalSum (f := fun y j => (point (pieceLength (a y) (b y) (n y))).mul
      (((F (p y)).map (n y)).toFun (cell (a y) (pieceLength (a y) (b y) (n y)) j)))
    terms (h.natPow (h.constant d nat Nat.one.succ) hn)).congr (fun _ => rfl)

/-- The level of the sums for a computable error is computable. -/
theorem levelAt {a b ε : Y → FiniteRatio} (ha : Computable C d ratio a)
    (hb : Computable C d ratio b) (hε : Computable C d ratio ε) :
    Computable C d nat (fun y => (F (p y)).level (a y) (b y) (ε y)) :=
  have len := h.ratioSub hb ha
  have w := computable_share h len hε
  (h.natMax (h.ceilLog2 (h.ratioMul len (h.ratioInv (hF.precisionAt h hp w))))
    (hF.stageAt h hp w)).congr (fun _ => rfl)

omit hp

/-- **Integrals between computable rational numbers.** The integrals of effective functions from `a`
to `b` are computable interval sequences. -/
theorem integral {a b : X → FiniteRatio} (ha : Computable C c ratio a)
    (hb : Computable C c ratio b) :
    Computable C (c.prod nat) interval (fun q => (F q.fst).integral (a q.fst) (b q.fst) q.snd) :=
  have i := h.identity (c.prod nat)
  have j := h.identity ((c.prod nat).prod ratio)
  have k := h.fst (h.fst j)
  have n := h.sampleLevel (μ := fun (q : Prod X Nat) => (F q.fst).level (a q.fst) (b q.fst))
    (hF.levelAt h k (h.compose ha k) (h.compose hb k) (h.snd j)) (h.snd i)
  (hF.enclosureAt h (h.fst i) (h.compose ha (h.fst i)) (h.compose hb (h.fst i)) n).congr
    (fun _ => rfl)

/-! ### The indefinite integral -/

/-- The maps of the indefinite integral are computable. -/
private theorem accumulated :
    Computable C (c.prod (nat.prod interval)) interval
      (fun q => (F q.fst).accumulated q.snd.fst q.snd.snd) :=
  have m := h.identity (c.prod (nat.prod interval))
  have n := h.fst (h.snd m)
  have i := h.identity ((c.prod (nat.prod interval)).prod nat)
  have q := h.fst i
  have l := h.compose (h.lower hF.domain) (h.fst m)
  have u := h.compose (h.upper hF.domain) (h.fst m)
  have pieces := computable_cell h (h.compose l q)
    (h.compose (computable_pieceLength h l u n) q) (h.snd i)
  have terms := h.intervalMul (computable_shareInterval h pieces (h.snd (h.snd q)))
    (hF.mapAt h (h.fst q) (h.fst (h.snd q)) pieces)
  (h.intervalSum (f := fun (q : Prod X (Prod Nat RatioInterval)) k =>
      let I := cell (D q.fst).lower (pieceLength (D q.fst).lower (D q.fst).upper q.snd.fst) k
      (share I q.snd.snd).mul (((F q.fst).map q.snd.fst).toFun I))
    terms (h.natPow (h.constant _ nat Nat.one.succ) n)).congr (fun _ => rfl)

/-- **Indefinite integrals.** The indefinite integral of an effective function from the lower end of
its domain is an effective function. -/
theorem indefinite : EffectiveFamily C c (fun x => (F x).indefinite) :=
  have j := h.identity (c.prod ratio)
  have ε := h.ratioHalf (h.snd j)
  have bound' := h.compose (hF.bound h) (h.fst j)
  have l := h.compose (h.lower hF.domain) (h.fst j)
  have u := h.compose (h.upper hF.domain) (h.fst j)
  ⟨hF.domain, hF.accumulated h, computable_share h bound' ε, hF.levelAt h (h.fst j) l u ε⟩

/-! ### Integrals between interval sequences -/

omit h hF in
private theorem integralBetween_eq {D : RatioInterval} (F : StreamExtension D)
    (x y : Nat → RatioInterval) (k : Nat) :
    Eq ((F.indefinite.eval (clamped D y) k.succ).add (F.indefinite.eval (clamped D x) k.succ).neg)
      (F.integralBetween x y k) := rfl

/-- **Integrals between computable interval sequences.** If the functions are effective and both
endpoints are computable interval sequences, the integrals between them are computable interval
sequences. -/
theorem integralBetween {x y : X → Nat → RatioInterval}
    (hx : Computable C (c.prod nat) interval (fun q => x q.fst q.snd))
    (hy : Computable C (c.prod nat) interval (fun q => y q.fst q.snd)) :
    Computable C (c.prod nat) interval
      (fun q => (F q.fst).integralBetween (x q.fst) (y q.fst) q.snd) :=
  have i := h.identity (c.prod nat)
  have next := h.prodMk (h.fst i) (h.natSucc (h.snd i))
  have G := hF.indefinite h
  have value := fun {z : X → Nat → RatioInterval}
      (hz : Computable C (c.prod nat) interval (fun q => z q.fst q.snd)) =>
    h.compose (G.eval h (x := fun x => clamped (D x) (z x))
      (computable_clamped h hF.domain hz)) next
  (h.intervalAdd (value hy) (h.intervalNeg (value hx))).congr
    (fun q => integralBetween_eq (F q.fst) (x q.fst) (y q.fst) q.snd)

end EffectiveFamily

end

namespace StreamExtension.Effective

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {D : RatioInterval} {F : StreamExtension D} (hF : F.Effective C)
include h hF

omit hF in
private theorem plain {f : Nat → RatioInterval}
    (hf : Computable C (nat.prod nat) interval (fun q => f q.snd)) :
    Computable C nat interval f :=
  have i := h.prodMk (h.constant nat nat Nat.zero) (h.identity nat)
  (h.compose hf i).congr (fun _ => rfl)

/-- **Values at computable arguments.** The value of an effective function at a computable interval
sequence is computable. -/
theorem eval {x : Nat → RatioInterval} (hx : Computable C nat interval x) :
    Computable C nat interval (F.eval x) :=
  plain h ((hF.family h nat).eval h (x := fun _ => x)
    (h.compose hx (h.snd (h.identity (nat.prod nat)))))

/-- The value of an effective function at a rational number is a computable interval sequence. -/
theorem stream (a : FiniteRatio) : Computable C nat interval (F.stream a) :=
  plain h ((hF.family h nat).stream h (a := fun _ => a) (h.constant nat ratio a))

/-- **The integral of an effective function between rational numbers** is a computable interval
sequence. -/
theorem integral (a b : FiniteRatio) : Computable C nat interval (F.integral a b) :=
  plain h ((hF.family h nat).integral h (a := fun _ => a) (b := fun _ => b)
    (h.constant nat ratio a) (h.constant nat ratio b))

/-- **The indefinite integral** of an effective function is an effective function. -/
theorem indefinite : F.indefinite.Effective C :=
  of_family h ((hF.family h nat).indefinite h)

/-- **The integral of an effective function between computable interval sequences** is a computable
interval sequence. -/
theorem integralBetween {x y : Nat → RatioInterval} (hx : Computable C nat interval x)
    (hy : Computable C nat interval y) : Computable C nat interval (F.integralBetween x y) :=
  have i := h.snd (h.identity (nat.prod nat))
  plain h ((hF.family h nat).integralBetween h (x := fun _ => x) (y := fun _ => y)
    (h.compose hx i) (h.compose hy i))

end StreamExtension.Effective

end Omega.Integral

namespace Omega.Logarithm

open Computability
open Coding (nat ratio interval)
open FiniteRatio (zero one Lt)
open Integral (EffectiveFamily)

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
include h

/-- **The logarithm is effective**, as a function of its domain, a rational interval with a positive
lower end. -/
theorem effectiveFamily_log {X : Type u} {c : Coding X} {D : X → RatioInterval}
    (hD : Computable C c interval D) (p : ∀ x, Lt zero (D x).lower) :
    EffectiveFamily C c (fun x => log (D x) (p x)) :=
  have one' := h.constant c ratio one
  have span' : Computable C c interval (fun x => span (D x)) :=
    h.intervalMk (h.ratioMin (h.lower hD) one') (h.ratioMax (h.upper hD) one')
  have I : EffectiveFamily C c (fun x => integral (D x) (p x)) :=
    (EffectiveFamily.reciprocal h span' (fun x => avoidsZero_span (p x))).indefinite h
  have a := ((I.neg h).stream h one')
  have J := EffectiveFamily.ofStream h span' (a := fun x => offset (D x) (p x)) a
    (fun x => (integral (D x) (p x)).neg.isDyadic_stream (one_inside_span (D x)))
  (I.add h J).restrict hD (fun x => inside_span (D x))

/-- **The logarithm is effective** on every rational interval with a positive lower end. -/
theorem effective_log (D : RatioInterval) (p : Lt zero D.lower) : (log D p).Effective C :=
  .of_family h (effectiveFamily_log h (h.constant nat interval D) (fun _ => p))

end Omega.Logarithm

/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Calculus.Functions.Elementary.Agreement
public import OmegaMath.Computability.EffectiveFunction.Integral
public import OmegaMath.Computability.IntervalMachine.Diagonal

/-!
Omega original.

Functions that are not effective. Every sequence of bits is turned into a number of `[0, 1]`: each
step takes the lowest or the highest quarter of the last interval. An interval sequence for this
number computes the bits, so the constant function with this value agrees with an effective function
at a rational point only if the bits are computable. Hence, for a class closed under search, some
stream extension shares no value with an effective one exactly when some function on the natural
numbers is outside the class. For a class with an enumeration, such as the primitive recursive
functions, a diagonal sequence of bits gives such a stream extension, and no effective family
contains all effective functions.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Le Lt Equivalent zero one dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-! ### Numbers from bits -/

/-- The lowest quarter of `J` for the bit `false` and the highest quarter for the bit `true`. -/
def digit (J : RatioInterval) (t : Bool) : RatioInterval :=
  Bool.rec (motive := fun _ => RatioInterval) J.lowerHalf.lowerHalf J.upperHalf.upperHalf t

/-- The interval sequence of the number with the bits `b`. It starts with `[0, 1]`, and step `n`
passes to the lowest or the highest quarter, by the bit number `n`. -/
def digits (b : Nat → Bool) (k : Nat) : RatioInterval :=
  Nat.rec (motive := fun _ => RatioInterval) ⟨zero, one⟩ (fun n J => digit J (b n)) k

private theorem digit_elim {J : RatioInterval} (P : RatioInterval → Prop)
    (l : P J.lowerHalf.lowerHalf) (u : P J.upperHalf.upperHalf) (t : Bool) : P (digit J t) :=
  Bool.rec (motive := fun t => P (digit J t)) l u t

private theorem width_digit (J : RatioInterval) (t : Bool) :
    Equivalent (digit J t).width J.width.half.half :=
  digit_elim (fun Q => Equivalent Q.width J.width.half.half)
    (equivalent_trans (width_lowerHalf J.lowerHalf) (FiniteRatio.half_congr (width_lowerHalf J)))
    (equivalent_trans (width_upperHalf J.upperHalf) (FiniteRatio.half_congr (width_upperHalf J))) t

private theorem digit_inside {J : RatioInterval} (o : J.Ordered) (t : Bool) :
    And (digit J t).Ordered (RatioInterval.Inside (digit J t) J) :=
  have m := midpoint_between o
  have l := midpoint_between (I := J.lowerHalf) m.left
  have u := midpoint_between (I := J.upperHalf) m.right
  digit_elim (fun Q => And Q.Ordered (RatioInterval.Inside Q J))
    (And.intro l.left (And.intro (FiniteRatio.le_refl _) (FiniteRatio.le_trans l.right m.right)))
    (And.intro u.right (And.intro (FiniteRatio.le_trans m.left u.left) (FiniteRatio.le_refl _))) t

private theorem quarter_dyadic {x : FiniteRatio} {k : Nat} (h : Equivalent x (dyadic k)) :
    Equivalent x.half.half (dyadic k.succ.succ) :=
  equivalent_trans (FiniteRatio.half_congr (equivalent_trans (FiniteRatio.half_congr h)
    (FiniteRatio.dyadic_mul k Nat.one))) (FiniteRatio.dyadic_mul k.succ Nat.one)

/-- The interval number `k` has width exactly `4 ^ -k`. -/
theorem width_digits (b : Nat → Bool) (k : Nat) :
    Equivalent (digits b k).width (dyadic (Nat.one.succ.mul k)) :=
  Nat.rec (motive := fun k => Equivalent (digits b k).width (dyadic (Nat.one.succ.mul k)))
    (FiniteRatio.sub_zero one)
    (fun n ih => equivalent_trans (width_digit (digits b n) (b n)) (quarter_dyadic ih)) k

/-- The interval sequence of every sequence of bits is ordered, nested and at most `2 ^ -k` wide at
level `k`. -/
theorem isDyadic_digits (b : Nat → Bool) : IsDyadic (digits b) :=
  have o : Ordered (digits b) := fun k =>
    Nat.rec (motive := fun k => (digits b k).Ordered) FiniteRatio.zero_le_one
      (fun n ih => (digit_inside ih (b n)).left) k
  IsDyadic.mk o (nested_of_step (fun n => (digit_inside (o n) (b n)).right))
    (fun k => FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (equivalent_trans
        (FiniteRatio.abs_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr (o k))) (width_digits b k)))
      (FiniteRatio.dyadic_le_iff.mpr (Eq.subst (motive := Nat.le k) (Nat.two_mul k).symm
        (Nat.le_add_left k k))))

/-! ### Bits from numbers -/

/-- The bit read off an interval `I`: whether it starts at or above the midpoint of `J`. -/
def readBit (J I : RatioInterval) : Bool := FiniteRatio.ble J.midpoint I.lower

/-- If `I` is at most a quarter as wide as `J` and overlaps the quarter of `J` that belongs to a
bit, this bit is read off `I`. -/
theorem readBit_eq {J I : RatioInterval} (pos : Lt zero J.width)
    (narrow : Le I.width J.width.half.half) {t : Bool}
    (v : RatioInterval.Overlap (digit J t) I) : Eq (readBit J I) t :=
  have away : ∀ z : Int, Eq (Int.rec (motive := fun _ => RatioInterval)
        (fun _ => J.lowerHalf.lowerHalf) (fun _ => J.upperHalf.upperHalf) z)
      (digit J (Bool.not (Int.rec (motive := fun _ => Bool) (fun _ => Bool.true)
        (fun _ => Bool.false) z))) := fun z =>
    Int.rec (motive := fun z => Eq (Int.rec (motive := fun _ => RatioInterval)
          (fun _ => J.lowerHalf.lowerHalf) (fun _ => J.upperHalf.upperHalf) z)
        (digit J (Bool.not (Int.rec (motive := fun _ => Bool) (fun _ => Bool.true)
          (fun _ => Bool.false) z)))) (fun _ => rfl) (fun _ => rfl) z
  have clear : Not (RatioInterval.Overlap (digit J (Bool.not (readBit J I))) I) :=
    Eq.subst (motive := fun Q => Not (RatioInterval.Overlap Q I)) (away _)
      (not_overlap_quarterAway pos narrow)
  have decide : ∀ s t, Not (RatioInterval.Overlap (digit J (Bool.not s)) I) →
      RatioInterval.Overlap (digit J t) I → Eq s t := fun s t =>
    Bool.rec (motive := fun s => Not (RatioInterval.Overlap (digit J (Bool.not s)) I) →
        RatioInterval.Overlap (digit J t) I → Eq s t)
      (Bool.rec (motive := fun t => Not (RatioInterval.Overlap (digit J Bool.true) I) →
          RatioInterval.Overlap (digit J t) I → Eq Bool.false t) (fun _ _ => rfl)
        (fun n v => False.elim (n v)) t)
      (Bool.rec (motive := fun t => Not (RatioInterval.Overlap (digit J Bool.false) I) →
          RatioInterval.Overlap (digit J t) I → Eq Bool.true t) (fun n v => False.elim (n v))
        (fun _ _ => rfl) t) s
  decide _ t clear v

/-- The intervals found by reading one bit after the other off the sequence `I`. The bit number `n`
is read at level `2 (n + 1)`. -/
def found (I : Nat → RatioInterval) (k : Nat) : RatioInterval :=
  Nat.rec (motive := fun _ => RatioInterval) ⟨zero, one⟩
    (fun n J => digit J (readBit J (I (clearLevel n)))) k

/-- **The bits are read back.** From every interval sequence of width at most `2 ^ -k` at level `k`
that overlaps the number with the bits `b` the reading finds these bits. -/
theorem readBit_found {b : Nat → Bool} {I : Nat → RatioInterval} (r : DyadicRate I)
    (v : Overlap (digits b) I) (n : Nat) :
    Eq (readBit (found I n) (I (clearLevel n))) (b n) :=
  have d := isDyadic_digits b
  have bit : ∀ n, Eq (readBit (digits b n) (I (clearLevel n))) (b n) := fun n =>
    have w := width_digits b n
    have l : Nat.le n.succ (clearLevel n) := Eq.subst (motive := Nat.le n.succ)
      (Nat.two_mul n.succ).symm (Nat.le_add_left n.succ n.succ)
    have i := d.nested n.succ (clearLevel n) l
    readBit_eq (FiniteRatio.lt_congr (equivalent_refl zero) (equivalent_symm w)
        (FiniteRatio.dyadic_pos _))
      (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (FiniteRatio.le_congr (equivalent_refl _)
        (equivalent_symm (quarter_dyadic w)) (r (clearLevel n))))
      (overlap_mono (v (clearLevel n)) i (RatioInterval.inside_refl _))
  have same : Eq (found I n) (digits b n) :=
    Nat.rec (motive := fun n => Eq (found I n) (digits b n)) rfl
      (fun n ih => (congrArg (fun J => digit J (readBit J (I (clearLevel n)))) ih).trans
        (congrArg (digit (digits b n)) (bit n))) n
  (congrArg (fun J => readBit J (I (clearLevel n))) same).trans (bit n)

end Omega.RatioInterval.Sequence

namespace Omega.Integral.StreamExtension

open Computability
open Coding (nat ratio interval)
open FiniteRatio (zero one)
open RatioInterval (Inside Ordered point)
open RatioInterval.Sequence (Overlap IsDyadic DyadicRate digits digit readBit readBit_found found)
open RatioInterval.Sequence (isDyadic_digits clearLevel diagonal not_overlap_diagonal)

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
include h

/-! ### Computable bits -/

/-- **A computable number has computable bits.** If a computable interval sequence of width at most
`2 ^ -k` at level `k` overlaps the number with the bits `b`, then `b` is computable. -/
theorem computable_of_overlap_digits {b : Nat → Bool} {I : Nat → RatioInterval}
    (hI : Computable C nat interval I) (r : DyadicRate I) (v : Overlap (digits b) I) :
    Computable C nat Coding.bool b :=
  have item : ∀ {X : Type} {d : Coding X} {J : X → RatioInterval} {n : X → Nat},
      Computable C d interval J → Computable C d nat n →
      Computable C d Coding.bool (fun x => readBit (J x) (I (clearLevel (n x)))) :=
    fun {_ d _ _} hJ hn => h.ratioBle (IntervalMachine.computable_midpoint h hJ)
      (h.lower (h.compose hI (h.natMul (h.constant d nat Nat.one.succ) (h.natSucc hn))))
  have i := h.identity (nat.prod (nat.prod interval))
  have J := h.snd (h.snd i)
  have step := h.boolCases
    (IntervalMachine.computable_lowerHalf h (IntervalMachine.computable_lowerHalf h J))
    (IntervalMachine.computable_upperHalf h (IntervalMachine.computable_upperHalf h J))
    (item J (h.fst (h.snd i)))
  have all : Computable C nat interval (found I) :=
    (h.natRec (s := fun q => digit q.snd.snd (readBit q.snd.snd (I (clearLevel q.snd.fst))))
      (h.constant nat interval ⟨zero, one⟩) step (h.identity nat)).congr (fun _ => rfl)
  (item all (h.identity nat)).congr (readBit_found r v)

/-- The interval sequence of a sequence of bits is computable exactly when the bits are. -/
theorem computable_digits_iff (b : Nat → Bool) :
    Iff (Computable C nat interval (digits b)) (Computable C nat Coding.bool b) :=
  Iff.intro
    (fun hI => computable_of_overlap_digits h hI (isDyadic_digits b).rate
      (RatioInterval.Sequence.overlap_self_iff.mpr (isDyadic_digits b).ordered))
    (fun hb =>
      have i := h.identity (nat.prod (nat.prod interval))
      have J := h.snd (h.snd i)
      (h.natRec (s := fun q => digit q.snd.snd (b q.snd.fst))
        (h.constant nat interval ⟨zero, one⟩)
        (h.boolCases (IntervalMachine.computable_lowerHalf h
            (IntervalMachine.computable_lowerHalf h J))
          (IntervalMachine.computable_upperHalf h (IntervalMachine.computable_upperHalf h J))
          (h.compose hb (h.fst (h.snd i)))) (h.identity nat)).congr (fun _ => rfl))

/-! ### Constant functions -/

omit h in
/-- The constant function on `D` whose value is the number with the bits `b`. -/
def ofBits (D : RatioInterval) (b : Nat → Bool) : StreamExtension D :=
  ofStream D (digits b) (isDyadic_digits b)

/-- The constant function with the bits `b` is effective exactly when `b` is computable. -/
theorem effective_ofBits_iff (D : RatioInterval) (b : Nat → Bool) :
    Iff ((ofBits D b).Effective C) (Computable C nat Coding.bool b) :=
  Iff.intro
    (fun hF => (computable_digits_iff h b).mp
      (have at' := h.prodMk (h.identity nat) (h.constant nat interval D)
      (h.compose hF.map at').congr (fun _ => rfl)))
    (fun hb => effective_ofStream h D ((computable_digits_iff h b).mpr hb) (isDyadic_digits b))

/-- **One common value is enough.** If the constant function with the bits `b` has the same value as
an effective function at one rational point, then `b` is computable. The two functions may have
different domains. -/
theorem computable_of_overlap_value {D E : RatioInterval} {b : Nat → Bool}
    {G : StreamExtension E} (hG : G.Effective C) {x : FiniteRatio} (i : Inside (point x) E)
    (v : Overlap ((ofBits D b).value x) (G.value x)) : Computable C nat Coding.bool b :=
  computable_of_overlap_digits h (hG.stream h x) (G.isDyadic_stream i).rate
    (RatioInterval.Sequence.overlap_sample (isDyadic_digits b).nested (G.nested_value i) v
      (fun k => k) _)

end

/-! ### When every function is effective -/

/-- The stream extension with the same maps and widths as `F` whose stage for the error `ε` is
greater by `f n`, where `n` is the code of `ε`. It has the same values as `F`. -/
def delayed {D : RatioInterval} (F : StreamExtension D) (f : Nat → Nat) : StreamExtension D where
  map := F.map
  nested := F.nested
  precision := F.precision
  precision_pos := F.precision_pos
  stage ε := (F.stage ε).add (f (ratio.code ε))
  narrow ε I n hε o i w l := F.narrow ε I n hε o i w (Nat.le_trans (Nat.le_add_right _ _) l)

/-- The three functions of a stream extension on codes, joined in one function on the natural
numbers. -/
def onCodes {D : RatioInterval} (F : StreamExtension D) : Nat → Nat := fun t =>
  Pairing.pair (interval.code ((F.map (Pairing.left t)).toFun (interval.decode (Pairing.right t))))
    (Pairing.pair (ratio.code (F.precision (ratio.decode t))) (F.stage (ratio.decode t)))

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
include h

/-- Every stream extension is given by one function on the natural numbers: it is effective exactly
when this function is in the class. -/
theorem effective_iff_onCodes {D : RatioInterval} (F : StreamExtension D) :
    Iff (F.Effective C) (C F.onCodes) :=
  (effective_iff h F).trans (Iff.intro
    (fun c => h.pair c.left (h.pair c.right.left c.right.right))
    (fun c =>
      have rate : C (fun t => Pairing.pair (ratio.code (F.precision (ratio.decode t)))
          (F.stage (ratio.decode t))) :=
        h.congr (h.comp h.right c) (fun _ => Pairing.right_pair _ _)
      And.intro (h.congr (h.comp h.left c) (fun _ => Pairing.left_pair _ _))
        (And.intro (h.congr (h.comp h.left rate) (fun _ => Pairing.left_pair _ _))
          (h.congr (h.comp h.right rate) (fun _ => Pairing.right_pair _ _)))))

/-- **Effectiveness depends on the presentation.** For an effective `F` the presentation with the
same maps and with stages greater by the values of `f` is effective exactly when `f` is in the
class. -/
theorem effective_delayed_iff {D : RatioInterval} {F : StreamExtension D} (hF : F.Effective C)
    (f : Nat → Nat) : Iff ((F.delayed f).Effective C) (C f) :=
  Iff.intro
    (fun g =>
      have difference : Computable C ratio nat (fun ε => f (ratio.code ε)) :=
        (h.natSub g.stage hF.stage).congr (fun _ => Nat.add_sub_cancel_left _ _)
      difference.elim (fun _ hg => h.congr hg.left (fun n =>
        have e := hg.right (ratio.decode n)
        have c := Coding.bijective_ratio n
        (congrArg _ c.symm).trans (e.trans (congrArg f c)))))
    (fun c => ⟨hF.map, hF.precision,
      h.natAdd hF.stage (Exists.intro f (And.intro c (fun _ => rfl)))⟩)

/-- Every stream extension on `D` is effective exactly when the class contains all functions on the
natural numbers. -/
theorem all_effective_iff (D : RatioInterval) :
    Iff (∀ F : StreamExtension D, F.Effective C) (∀ f, C f) :=
  Iff.intro
    (fun g f => (effective_delayed_iff h (effective_constant h D zero) f).mp (g _))
    (fun all F => (effective_iff_onCodes h F).mpr (all _))

/-- Some stream extension on `D` is not effective exactly when some function on the natural numbers
is outside the class. The stream extension may have the same values as an effective one. -/
theorem exists_not_effective_iff (D : RatioInterval) :
    Iff (Exists (fun F : StreamExtension D => Not (F.Effective C)))
      (Exists (fun f : Nat → Nat => Not (C f))) :=
  Iff.intro
    (fun g => g.elim (fun F hF => Exists.intro F.onCodes (fun c =>
      hF ((effective_iff_onCodes h F).mpr c))))
    (fun g => g.elim (fun f hf => Exists.intro ((constant D zero).delayed f) (fun c =>
      hf ((effective_delayed_iff h (effective_constant h D zero) f).mp c))))

end

/-! ### When every function has the values of an effective one -/

/-- The graph of `f` as a sequence of bits: the bit with the number of the pair `(n, m)` is `true`
exactly when `f n ≤ m`. -/
def graphBits (f : Nat → Nat) : Nat → Bool := fun t =>
  Nat.ble (f (Pairing.left t)) (Pairing.right t)

/-- In a class that is closed under search, the bits of the graph of `f` are computable exactly when
`f` is in the class: `f n` is the least `m` with `f n ≤ m`. -/
theorem computable_graphBits_iff {C : (Nat → Nat) → Prop} (hC : SearchClosed C) (f : Nat → Nat) :
    Iff (Computable C nat Coding.bool (graphBits f)) (C f) :=
  have h := hC.closed
  let above : Prod Nat Nat → Bool := fun q => Nat.ble (f q.fst) q.snd
  let p : Prod Nat Nat → Nat := fun q =>
    Bool.rec (motive := fun _ => Nat) Nat.one Nat.zero (above q)
  have zero_of : ∀ {t : Bool}, Eq t Bool.true →
      Eq (Bool.rec (motive := fun _ => Nat) Nat.one Nat.zero t) Nat.zero := fun e =>
    congrArg (fun t => Bool.rec (motive := fun _ => Nat) Nat.one Nat.zero t) e
  have true_of : ∀ t : Bool, Eq (Bool.rec (motive := fun _ => Nat) Nat.one Nat.zero t) Nat.zero →
      Eq t Bool.true := fun t =>
    Bool.rec (motive := fun t => Eq (Bool.rec (motive := fun _ => Nat) Nat.one Nat.zero t)
      Nat.zero → Eq t Bool.true) (fun e => False.elim (Nat.succ_ne_zero Nat.zero e))
      (fun _ => rfl) t
  have least : ∀ n, IsLeastZero (fun m => p (Prod.mk n m)) (f n) := fun n =>
    And.intro (zero_of (Nat.ble_eq_true_of_le (Nat.le_refl (f n))))
      (fun _ l e => Nat.not_le_of_lt l (Nat.le_of_ble_eq_true (true_of _ e)))
  Iff.intro
    (fun bits =>
      have code : Computable C (nat.prod nat) Coding.bool above :=
        (h.compose bits (c := nat.prod nat) (f := fun q => Pairing.pair q.fst q.snd)
          (Exists.intro (fun t => t) (And.intro h.id (fun _ => rfl)))).congr (fun q =>
            Eq.map₂ (fun a b => above (Prod.mk a b)) (Pairing.left_pair q.fst q.snd)
              (Pairing.right_pair q.fst q.snd))
      have hp : Computable C (nat.prod nat) nat p :=
        h.boolCases (h.constant _ nat Nat.one) (h.constant _ nat Nat.zero) code
      h.computable_nat_iff.mp (computable_leastZero hC (Coding.bijective_nat.recodes h) hp least))
    (fun c => h.natBle (h.computable_nat_iff.mpr (h.comp c h.left))
      (h.computable_nat_iff.mpr h.right))

/-- **The exact limit.** Let the class be closed under search, for example the total recursive
functions, and let `D` contain a rational number. Some stream extension on `D` has no value in
common with any effective stream extension, at any rational point of the domain of this one, exactly
when some function on the natural numbers is outside the class. -/
theorem exists_overlaps_no_effective_iff {C : (Nat → Nat) → Prop} (hC : SearchClosed C)
    {D : RatioInterval} {a : FiniteRatio} (i : Inside (point a) D) :
    Iff (Exists (fun F : StreamExtension D => ∀ (E : RatioInterval) (G : StreamExtension E),
        G.Effective C → ∀ x, Inside (point x) E → Not (Overlap (F.value x) (G.value x))))
      (Exists (fun f : Nat → Nat => Not (C f))) :=
  have h := hC.closed
  Iff.intro
    (fun g => (exists_not_effective_iff h D).mp (g.elim (fun F hF => Exists.intro F (fun c =>
      hF D F c a i (RatioInterval.Sequence.overlap_self_iff.mpr (F.ordered_value i))))))
    (fun g => g.elim (fun f hf => Exists.intro (ofBits D (graphBits f)) (fun _ _ hG _ j v =>
      hf ((computable_graphBits_iff hC f).mp (computable_of_overlap_value h hG j v)))))

/-- Let the class be closed under search and let `a` be a rational number in `D`. Every stream
extension on `D` has the same value at `a` as some effective one exactly when the class contains all
functions on the natural numbers. -/
theorem all_overlaps_effective_iff {C : (Nat → Nat) → Prop} (hC : SearchClosed C)
    {D : RatioInterval} {a : FiniteRatio} (i : Inside (point a) D) :
    Iff (∀ F : StreamExtension D, Exists (fun G : StreamExtension D =>
        And (G.Effective C) (Overlap (F.value a) (G.value a)))) (∀ f, C f) :=
  have h := hC.closed
  Iff.intro
    (fun g f => (g (ofBits D (graphBits f))).elim (fun _ hG =>
      (computable_graphBits_iff hC f).mp (computable_of_overlap_value h hG.left i hG.right)))
    (fun all F => Exists.intro F (And.intro ((all_effective_iff h D).mpr all F)
      (RatioInterval.Sequence.overlap_self_iff.mpr (F.ordered_value i))))

/-! ### Functions that are not effective -/

/-- The bits that differ from every function of the list `e` on the diagonal: the bit number `n` is
`true` exactly when `e n n` is zero. -/
def diagonalBits (e : Nat → Nat → Nat) : Nat → Bool := fun n =>
  Nat.rec (motive := fun _ => Bool) Bool.true (fun _ _ => Bool.false) (e n n)

/-- The diagonal bits of a list that contains all functions of the class are not computable. -/
theorem not_computable_diagonalBits {C : (Nat → Nat) → Prop} (e : Nat → Nat → Nat)
    (all : ∀ g, C g → Exists (fun n => ∀ k, Eq (e n k) (g k))) :
    Not (Computable C nat Coding.bool (diagonalBits e)) := fun c =>
  have differ : ∀ t : Nat, Not (Eq t (Coding.bool.code
      (Nat.rec (motive := fun _ => Bool) Bool.true (fun _ _ => Bool.false) t))) := fun t =>
    Nat.rec (motive := fun t => Not (Eq t (Coding.bool.code
        (Nat.rec (motive := fun _ => Bool) Bool.true (fun _ _ => Bool.false) t))))
      (fun e => Nat.succ_ne_zero Nat.zero e.symm) (fun k _ e => Nat.succ_ne_zero k e) t
  c.elim (fun g hg => (all g hg.left).elim (fun n hn =>
    differ (e n n) ((hn n).trans (hg.right n))))

/-- **A function that is not effective.** Let the list `e` contain all functions of a class closed
under recursion. Then on every domain there is a constant stream extension that has no value in
common with any effective stream extension at any rational point. -/
theorem exists_overlaps_no_effective {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
    (e : Nat → Nat → Nat) (all : ∀ g, C g → Exists (fun n => ∀ k, Eq (e n k) (g k)))
    (D : RatioInterval) : Exists (fun F : StreamExtension D =>
      ∀ (E : RatioInterval) (G : StreamExtension E), G.Effective C → ∀ x, Inside (point x) E →
        Not (Overlap (F.value x) (G.value x))) :=
  Exists.intro (ofBits D (diagonalBits e)) (fun _ _ hG _ i v =>
    not_computable_diagonalBits e all (computable_of_overlap_value h hG i v))

/-- **Recursive and primitive recursive functions.** On every domain some stream extension is
effective for the total recursive functions and has no value in common with any stream extension
that is effective for the primitive recursive functions, at any rational point. -/
theorem exists_recursive_overlaps_no_primitiveRecursive (D : RatioInterval) :
    Exists (fun F : StreamExtension D => And (F.Effective Recursive)
      (∀ (E : RatioInterval) (G : StreamExtension E), G.Effective PrimitiveRecursive →
        ∀ x, Inside (point x) E → Not (Overlap (F.value x) (G.value x)))) :=
  have h := recursive_closed
  have value : Computable Recursive nat nat (fun n => Program.value n n) :=
    (h.compose (h.computable_nat_iff.mpr Program.recursive_value)
      (c := nat) (f := fun n => Pairing.pair n n)
      (h.computable_nat_iff.mpr (h.pair h.id h.id))).congr (fun n =>
        Eq.map₂ Program.value (Pairing.left_pair n n) (Pairing.right_pair n n))
  have bits : Computable Recursive nat Coding.bool (diagonalBits Program.value) :=
    h.natCases (h.constant nat Coding.bool Bool.true)
      (h.constant (nat.prod nat) Coding.bool Bool.false) value
  Exists.intro (ofBits D (diagonalBits Program.value)) (And.intro
    ((effective_ofBits_iff h D _).mpr bits) (fun _ _ hG _ i v =>
      not_computable_diagonalBits Program.value (fun _ hg => Program.exists_program hg)
        (computable_of_overlap_value primitiveRecursive_closed hG i v)))

/-- **No effective list of the effective functions.** For every effective family of stream
extensions, numbered by the natural numbers, and every domain there is an effective constant stream
extension that differs from each member of the family at the lower end of the domain of this member,
if the endpoints of this domain are in order. -/
theorem exists_effective_not_in_family {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
    {D : Nat → RatioInterval} {F : ∀ n, StreamExtension (D n)} (hF : EffectiveFamily C nat F)
    (E : RatioInterval) : Exists (fun G : StreamExtension E => And (G.Effective C)
      (∀ n, Ordered (D n) →
        Not (Overlap (G.value (D n).lower) ((F n).value (D n).lower)))) :=
  let list : Nat → Nat → RatioInterval := fun n => (F n).stream (D n).lower
  have c : Computable C (nat.prod nat) interval (fun q => list q.fst q.snd) :=
    hF.stream h (h.lower hF.domain)
  have d := RatioInterval.Sequence.isDyadic_diagonal list
  have apart : ∀ n, Ordered (D n) →
      Not (Overlap (diagonal list) ((F n).value (D n).lower)) := fun n o v =>
    have i : Inside (point (D n).lower) (D n) := And.intro (FiniteRatio.le_refl _) o
    have r : DyadicRate (list n) := ((F n).isDyadic_stream i).rate
    have v' : Overlap (diagonal list) (list n) :=
      RatioInterval.Sequence.overlap_sample (I := diagonal list) d.nested ((F n).nested_value i) v
        (fun k => k) (RatioInterval.Sequence.sampleLevel (F n).stage)
    not_overlap_diagonal (F := list) (n := n) (r (clearLevel n)) (v' (clearLevel n))
  Exists.intro (ofStream E (diagonal list) d) (And.intro
    (effective_ofStream h E (IntervalMachine.computable_diagonal h (F := list) c) d) apart)

end Omega.Integral.StreamExtension

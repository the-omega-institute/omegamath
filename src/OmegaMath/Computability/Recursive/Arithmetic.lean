/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.Recursive.Coding
public import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Data.Int
public import OmegaInit.Data.Nat.MinMax

/-!
Omega original.

Arithmetic of natural numbers and integers on codes, for every class of functions closed under
recursion: sums, differences, products, powers, maxima and the order of natural numbers, and sums,
negatives, products, absolute values and the sign of integers.
-/

noncomputable section

@[expose] public section

namespace Omega.Computability

open Omega Pairing
open Coding (nat)

namespace RecursionClosed

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {Y : Type v} {c : Coding X} {d : Coding Y}
include h

/-! ### Natural numbers -/

section

variable {m n : X → Nat} (hm : Computable C c nat m) (hn : Computable C c nat n)
include hm hn

/-- Sums of natural numbers are computable. -/
theorem natAdd : Computable C c nat (fun x => (m x).add (n x)) :=
  have i := h.identity (c.prod (nat.prod nat))
  (h.natRec hm (h.natSucc (h.snd (h.snd i))) hn).congr (fun x =>
    Nat.rec (motive := fun k => Eq (Nat.rec (motive := fun _ => Nat) (m x)
      (fun _ y => Nat.succ y) k) ((m x).add k)) rfl (fun _ ih => congrArg Nat.succ ih) (n x))

omit hn in
/-- The predecessor is computable. -/
theorem natPred : Computable C c nat (fun x => (m x).pred) :=
  (h.natCases (h.constant c nat Nat.zero) (h.snd (h.identity (c.prod nat))) hm).congr (fun x =>
    Nat.rec (motive := fun k => Eq (Nat.rec (motive := fun _ => Nat) Nat.zero
      (fun i _ => i) k) k.pred) rfl (fun _ _ => rfl) (m x))

/-- Truncated differences of natural numbers are computable. -/
theorem natSub : Computable C c nat (fun x => (m x).sub (n x)) :=
  have i := h.identity (c.prod (nat.prod nat))
  (h.natRec hm (h.natPred (h.snd (h.snd i))) hn).congr (fun x =>
    Nat.rec (motive := fun k => Eq (Nat.rec (motive := fun _ => Nat) (m x)
      (fun _ y => Nat.pred y) k) ((m x).sub k)) rfl (fun _ ih => congrArg Nat.pred ih) (n x))

/-- Products of natural numbers are computable. -/
theorem natMul : Computable C c nat (fun x => (m x).mul (n x)) :=
  have i := h.identity (c.prod (nat.prod nat))
  (h.natRec (h.constant c nat Nat.zero)
    (h.natAdd (h.snd (h.snd i)) (h.compose hm (h.fst i))) hn).congr (fun x =>
    Nat.rec (motive := fun k => Eq (Nat.rec (motive := fun _ => Nat) Nat.zero
      (fun _ y => Nat.add y (m x)) k) ((m x).mul k)) rfl
      (fun _ ih => congrArg (fun y => Nat.add y (m x)) ih) (n x))

/-- Powers of natural numbers are computable. -/
theorem natPow : Computable C c nat (fun x => (m x).pow (n x)) :=
  have i := h.identity (c.prod (nat.prod nat))
  (h.natRec (h.constant c nat Nat.zero.succ)
    (h.natMul (h.snd (h.snd i)) (h.compose hm (h.fst i))) hn).congr (fun x =>
    Nat.rec (motive := fun k => Eq (Nat.rec (motive := fun _ => Nat) Nat.zero.succ
      (fun _ y => Nat.mul y (m x)) k) ((m x).pow k)) rfl
      (fun _ ih => congrArg (fun y => Nat.mul y (m x)) ih) (n x))

/-- The greater of two computable natural numbers is computable. -/
theorem natMax : Computable C c nat (fun x => Nat.max (m x) (n x)) :=
  (h.natAdd (h.natSub hm hn) hn).congr (fun x => (Nat.le_total (m x) (n x)).elim
    (fun l => (congrArg (fun k : Nat => k.add (n x)) (Nat.sub_eq_zero_of_le l)).trans
      ((Nat.zero_add (n x)).trans (Nat.max_eq_right l).symm))
    (fun l => (Nat.sub_add_cancel l).trans (Nat.max_eq_left l).symm))

/-- The comparison of two computable natural numbers is computable. -/
theorem natBle : Computable C c Coding.bool (fun x => Nat.ble (m x) (n x)) :=
  (h.natCases (h.constant c Coding.bool Bool.true) (h.constant (c.prod nat) Coding.bool Bool.false)
    (h.natSub hm hn)).congr (fun x => (Nat.lt_or_ge (n x) (m x)).elim
      (fun l => (Nat.eq_zero_or_eq_succ_pred ((m x).sub (n x))).elim
        (fun e => False.elim (Nat.lt_irrefl Nat.zero
          (Eq.subst (motive := Nat.lt Nat.zero) e (Nat.zero_lt_sub_of_lt l))))
        (fun e => (congrArg (fun k => Nat.rec (motive := fun _ => Bool) Bool.true
          (fun _ _ => Bool.false) k) e).trans (Bool.eq_false_of_ne_true (fun t =>
            Nat.not_le_of_lt l (Nat.le_of_ble_eq_true t))).symm))
      (fun l => (congrArg (fun k => Nat.rec (motive := fun _ => Bool) Bool.true
        (fun _ _ => Bool.false) k) (Nat.sub_eq_zero_of_le l)).trans
          (Nat.ble_eq_true_of_le l).symm))

/-- The equality test of two computable natural numbers is computable. -/
theorem natEq : Computable C c Coding.bool (fun x => Arithmetic.natEq (m x) (n x)) :=
  let both : Bool → Bool → Bool := fun s t => Bool.rec (motive := fun _ => Bool) Bool.false t s
  have never : ∀ s t, Eq t Bool.false → Eq (both s t) Bool.false := fun s _ e =>
    Bool.rec (motive := fun s => Eq (both s _) Bool.false) rfl e s
  have wrong : ∀ {a b : Nat}, Nat.lt b a → Eq (Nat.ble a b) Bool.false := fun l =>
    Bool.eq_false_of_ne_true (fun t => Nat.not_le_of_lt l (Nat.le_of_ble_eq_true t))
  have always : ∀ a, Eq (both (Nat.ble a a) (Nat.ble a a)) Bool.true := fun a =>
    have r := Nat.ble_eq_true_of_le (Nat.le_refl a)
    Eq.map₂ both r r
  (h.boolCases (h.constant c Coding.bool Bool.false) (h.natBle hn hm) (h.natBle hm hn)).congr
    (fun x => Arithmetic.natEq_cases (m x) (n x)
      (Eq (both (Nat.ble (m x) (n x)) (Nat.ble (n x) (m x))))
      (fun e => Eq.subst (motive := fun b => Eq (both (Nat.ble (m x) b) (Nat.ble b (m x)))
        Bool.true) e (always (m x)))
      (fun ne => (Nat.lt_or_ge (m x) (n x)).elim (fun l => never _ _ (wrong l))
        (fun l => congrArg (fun s => both s (Nat.ble (n x) (m x)))
          (wrong (Nat.lt_of_le_of_ne l (fun e => ne e.symm))))))

end

end RecursionClosed

/-! ### Disjoint unions -/

/-- A number split into the remainder zero or one and its half, by counting: from `(0, m)` to
`(1, m)`, and from `(1, m)` to `(0, m + 1)`. -/
def parity (n : Nat) : Prod Nat Nat :=
  Nat.rec (motive := fun _ => Prod Nat Nat) (Prod.mk Nat.zero Nat.zero)
    (fun _ s => Nat.rec (motive := fun _ => Prod Nat Nat) (Prod.mk Nat.zero.succ s.snd)
      (fun _ _ => Prod.mk Nat.zero s.snd.succ) s.fst) n

private theorem double_succ (n : Nat) : Eq (n.succ.add n.succ) (n.add n).succ.succ :=
  congrArg Nat.succ (Nat.succ_add n n)

/-- An even number has remainder zero. -/
theorem parity_double (n : Nat) : Eq (parity (n.add n)) (Prod.mk Nat.zero n) :=
  Nat.rec (motive := fun n => Eq (parity (n.add n)) (Prod.mk Nat.zero n)) rfl
    (fun n ih => (congrArg parity (double_succ n)).trans
      (congrArg (fun s : Prod Nat Nat =>
        let t := Nat.rec (motive := fun _ => Prod Nat Nat) (Prod.mk Nat.zero.succ s.snd)
          (fun _ _ => Prod.mk Nat.zero s.snd.succ) s.fst
        Nat.rec (motive := fun _ => Prod Nat Nat) (Prod.mk Nat.zero.succ t.snd)
          (fun _ _ => Prod.mk Nat.zero t.snd.succ) t.fst) ih)) n

/-- An odd number has remainder one. -/
theorem parity_double_succ (n : Nat) : Eq (parity (n.add n).succ) (Prod.mk Nat.zero.succ n) :=
  congrArg (fun s : Prod Nat Nat => Nat.rec (motive := fun _ => Prod Nat Nat)
    (Prod.mk Nat.zero.succ s.snd) (fun _ _ => Prod.mk Nat.zero s.snd.succ) s.fst)
    (parity_double n)

private def unsplit (s : Prod Nat Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (s.snd.add s.snd) (fun _ _ => (s.snd.add s.snd).succ) s.fst

private theorem unsplit_parity (n : Nat) : Eq (unsplit (parity n)) n :=
  have step : ∀ t m, Eq (unsplit (Nat.rec (motive := fun _ => Prod Nat Nat)
      (Prod.mk Nat.zero.succ m) (fun _ _ => Prod.mk Nat.zero m.succ) t))
      (unsplit (Prod.mk t m)).succ := fun t m =>
    Nat.rec (motive := fun t => Eq (unsplit (Nat.rec (motive := fun _ => Prod Nat Nat)
      (Prod.mk Nat.zero.succ m) (fun _ _ => Prod.mk Nat.zero m.succ) t))
      (unsplit (Prod.mk t m)).succ) rfl (fun _ _ => double_succ m) t
  Nat.rec (motive := fun n => Eq (unsplit (parity n)) n) rfl
    (fun n ih => (step (parity n).fst (parity n).snd).trans (congrArg Nat.succ ih)) n

/-- The elements of the first part of a disjoint union have even codes and those of the second part
odd ones. -/
def Coding.sum {X : Type u} {Y : Type v} (c : Coding X) (d : Coding Y) : Coding (Sum X Y) :=
  let code : Sum X Y → Nat := fun z => Sum.rec (motive := fun _ => Nat)
    (fun x => (c.code x).add (c.code x)) (fun y => ((d.code y).add (d.code y)).succ) z
  let read : Prod Nat Nat → Sum X Y := fun s => Nat.rec (motive := fun _ => Sum X Y)
    (Sum.inl (c.decode s.snd)) (fun _ _ => Sum.inr (d.decode s.snd)) s.fst
  ⟨code, fun n => read (parity n),
    fun z => Sum.rec (motive := fun z => Eq (read (parity (code z))) z)
      (fun x => (congrArg read (parity_double (c.code x))).trans
        (congrArg Sum.inl (c.decode_code x)))
      (fun y => (congrArg read (parity_double_succ (d.code y))).trans
        (congrArg Sum.inr (d.decode_code y))) z⟩

/-- Every natural number is the code of an element of a disjoint union, if this holds for both
parts. -/
theorem Coding.bijective_sum {X : Type u} {Y : Type v} {c : Coding X} {d : Coding Y}
    (hc : c.Bijective) (hd : d.Bijective) : (c.sum d).Bijective := fun n =>
  (Nat.rec (motive := fun t => ∀ m, Eq ((c.sum d).code (Nat.rec (motive := fun _ => Sum X Y)
      (Sum.inl (c.decode m)) (fun _ _ => Sum.inr (d.decode m)) t)) (unsplit (Prod.mk t m)))
    (fun m => congrArg (fun k : Nat => k.add k) (hc m))
    (fun _ _ m => congrArg (fun k : Nat => (k.add k).succ) (hd m)) (parity n).fst
      (parity n).snd).trans (unsplit_parity n)

/-- The code of the nonnegative integer `n` is `2 n`, and that of the negative integer
`-(n + 1)` is `2 n + 1`. -/
def Coding.int : Coding Int :=
  (nat.sum nat).retract
    (fun z => Int.rec (motive := fun _ => Sum Nat Nat) Sum.inl Sum.inr z)
    (fun z => Sum.rec (motive := fun _ => Int) Int.ofNat Int.negSucc z)
    (fun z => Int.rec (motive := fun z => Eq (Sum.rec (motive := fun _ => Int) Int.ofNat
      Int.negSucc (Int.rec (motive := fun _ => Sum Nat Nat) Sum.inl Sum.inr z)) z)
      (fun _ => rfl) (fun _ => rfl) z)

open Coding (int)

/-- Every natural number is the code of an integer. -/
theorem Coding.bijective_int : Bijective int :=
  bijective_retract (bijective_sum bijective_nat bijective_nat) (fun z =>
    Sum.rec (motive := fun z => Eq (Int.rec (motive := fun _ => Sum Nat Nat) Sum.inl Sum.inr
      (Sum.rec (motive := fun _ => Int) Int.ofNat Int.negSucc z)) z)
      (fun _ => rfl) (fun _ => rfl) z)

namespace RecursionClosed

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type t}
variable {c : Coding X} {d : Coding Y} {e : Coding Z} {k : Coding W}
include h

/-- The first inclusion into a disjoint union is computable. -/
theorem inl (e : Coding Z) {f : X → Y} (hf : Computable C c d f) :
    Computable C c (d.sum e) (fun x => Sum.inl (f x)) :=
  hf.elim (fun u hu =>
    have m := h.computable_nat_iff.mpr hu.left
    Exists.intro (fun n => (u n).add (u n)) (And.intro (h.computable_nat_iff.mp (h.natAdd m m))
      (fun x => congrArg (fun n : Nat => n.add n) (hu.right x))))

/-- The second inclusion into a disjoint union is computable. -/
theorem inr (d : Coding Y) {f : X → Z} (hf : Computable C c e f) :
    Computable C c (d.sum e) (fun x => Sum.inr (f x)) :=
  hf.elim (fun u hu =>
    have m := h.computable_nat_iff.mpr hu.left
    Exists.intro (fun n => ((u n).add (u n)).succ)
      (And.intro (h.computable_nat_iff.mp (h.natSucc (h.natAdd m m)))
        (fun x => congrArg (fun n : Nat => (n.add n).succ) (hu.right x))))

/-- The remainder and the half of a computable natural number are computable. -/
theorem parity {n : X → Nat} (hn : Computable C c nat n) :
    Computable C c (nat.prod nat) (fun x => Computability.parity (n x)) :=
  have i := h.identity (c.prod (nat.prod (nat.prod nat)))
  have s := h.snd (h.snd i)
  have j := h.identity ((c.prod (nat.prod (nat.prod nat))).prod nat)
  have odd := h.prodMk (h.constant (c.prod (nat.prod (nat.prod nat))) nat Nat.zero.succ) (h.snd s)
  have even := h.prodMk (h.constant ((c.prod (nat.prod (nat.prod nat))).prod nat) nat Nat.zero)
    (h.natSucc (h.snd (h.compose s (h.fst j))))
  h.natRec (h.constant c (nat.prod nat) (Prod.mk Nat.zero Nat.zero))
    (h.natCases odd even (h.fst s)) hn

/-- **Case distinction on a disjoint union.** -/
theorem sumCases {f : Prod X Y → W} {g : Prod X Z → W} {z : X → Sum Y Z}
    (hf : Computable C (c.prod d) k f) (hg : Computable C (c.prod e) k g)
    (hz : Computable C c (d.sum e) z) :
    Computable C c k (fun x => Sum.rec (motive := fun _ => W) (fun y => f (Prod.mk x y))
      (fun y => g (Prod.mk x y)) (z x)) :=
  hf.elim (fun u hu => hg.elim (fun v hv => hz.elim (fun w hw =>
    let choose : Nat → Prod Nat Nat → Nat := fun m s => Nat.rec (motive := fun _ => Nat)
      (u (pair m s.snd)) (fun _ _ => v (pair m s.snd)) s.fst
    have split := h.parity (h.computable_nat_iff.mpr hw.left)
    have code : ∀ {r : Nat → Nat}, C r →
        Computable C nat nat (fun m => r (pair m (Computability.parity (w m)).snd)) :=
      fun hr => h.apply hr (h.computable_nat_iff.mpr (h.pair h.id
        (h.computable_nat_iff.mp (h.snd split))))
    have whole : Computable C nat nat (fun m => choose m (Computability.parity (w m))) :=
      h.natCases (code hu.left) (h.compose (code hv.left) (h.fst (h.identity (nat.prod nat))))
        (h.fst split)
    Exists.intro _ (And.intro (h.computable_nat_iff.mp whole) (fun x =>
      (congrArg (fun n => choose (c.code x) (Computability.parity n)) (hw.right x)).trans
        (Sum.rec (motive := fun y => Eq (choose (c.code x)
            (Computability.parity ((d.sum e).code y)))
            (k.code (Sum.rec (motive := fun _ => W) (fun y => f (Prod.mk x y))
              (fun y => g (Prod.mk x y)) y)))
          (fun y => (congrArg (choose (c.code x)) (parity_double _)).trans
            (hu.right (Prod.mk x y)))
          (fun y => (congrArg (choose (c.code x)) (parity_double_succ _)).trans
            (hv.right (Prod.mk x y))) (z x)))))))

/-! ### Integers -/

/-- The nonnegative integer of a computable natural number is computable. -/
theorem ofNat {n : X → Nat} (hn : Computable C c nat n) :
    Computable C c int (fun x => Int.ofNat (n x)) :=
  Computable.build (h.inl nat hn)

/-- The negative integer `-(n + 1)` of a computable natural number `n` is computable. -/
theorem negSucc {n : X → Nat} (hn : Computable C c nat n) :
    Computable C c int (fun x => Int.negSucc (n x)) :=
  Computable.build (h.inr nat hn)

/-- **Case distinction on the sign of an integer.** -/
theorem intCases {f g : Prod X Nat → Y} {z : X → Int} (hf : Computable C (c.prod nat) d f)
    (hg : Computable C (c.prod nat) d g) (hz : Computable C c int z) :
    Computable C c d (fun x => Int.rec (motive := fun _ => Y) (fun n => f (Prod.mk x n))
      (fun n => g (Prod.mk x n)) (z x)) :=
  (h.sumCases hf hg (Computable.describe hz)).congr (fun x =>
    Int.rec (motive := fun z => Eq (Sum.rec (motive := fun _ => Y) (fun n => f (Prod.mk x n))
        (fun n => g (Prod.mk x n)) (Int.rec (motive := fun _ => Sum Nat Nat) Sum.inl Sum.inr z))
        (Int.rec (motive := fun _ => Y) (fun n => f (Prod.mk x n)) (fun n => g (Prod.mk x n)) z))
      (fun _ => rfl) (fun _ => rfl) (z x))

/-- A computable value is chosen by the sign of a computable integer. -/
theorem bySign {f g : X → Y} {z : X → Int} (hf : Computable C c d f) (hg : Computable C c d g)
    (hz : Computable C c int z) :
    Computable C c d (fun x => Int.rec (motive := fun _ => Y) (fun _ => f x) (fun _ => g x)
      (z x)) :=
  have i := h.identity (c.prod nat)
  h.intCases (h.compose hf (h.fst i)) (h.compose hg (h.fst i)) hz

/-- The absolute value of a computable integer is computable. -/
theorem natAbs {z : X → Int} (hz : Computable C c int z) :
    Computable C c nat (fun x => (z x).natAbs) :=
  have i := h.snd (h.identity (c.prod nat))
  (h.intCases i (h.natSucc i) hz).congr (fun x =>
    Int.rec (motive := fun z => Eq (Int.rec (motive := fun _ => Nat) (fun n => n)
      (fun n => Nat.succ n) z) z.natAbs) (fun _ => rfl) (fun _ => rfl) (z x))

/-- The negative of a computable natural number, as an integer, is computable. -/
theorem negOfNat {n : X → Nat} (hn : Computable C c nat n) :
    Computable C c int (fun x => Int.negOfNat (n x)) :=
  (h.natCases (h.constant c int (Int.ofNat Nat.zero))
    (h.negSucc (h.snd (h.identity (c.prod nat)))) hn).congr (fun x =>
    Nat.rec (motive := fun n => Eq (Nat.rec (motive := fun _ => Int) (Int.ofNat Nat.zero)
      (fun i _ => Int.negSucc i) n) (Int.negOfNat n)) rfl (fun _ _ => rfl) (n x))

/-- The difference of two computable natural numbers, as an integer, is computable. -/
theorem subNatNat {m n : X → Nat} (hm : Computable C c nat m) (hn : Computable C c nat n) :
    Computable C c int (fun x => Int.subNatNat (m x) (n x)) :=
  (h.natCases (h.ofNat (h.natSub hm hn)) (h.negSucc (h.snd (h.identity (c.prod nat))))
    (h.natSub hn hm)).congr (fun x =>
    let value : Nat → Nat → Nat → Int := fun m n k => Nat.rec (motive := fun _ => Int)
      (Int.ofNat (m.sub n)) (fun i _ => Int.negSucc i) k
    Int.subNatNat_elim (m x) (n x) (fun m n z => Eq (value m n (n.sub m)) z)
      (fun i n => (congrArg (value (n.add i) n)
        (Nat.sub_eq_zero_of_le (Nat.le_add_right n i))).trans
        (congrArg Int.ofNat (Nat.add_sub_cancel_left n i)))
      (fun i m => congrArg (value m (m.add i.succ)) (Nat.add_sub_cancel_left m i.succ)))

/-- The negative of a computable integer is computable. -/
theorem intNeg {z : X → Int} (hz : Computable C c int z) :
    Computable C c int (fun x => (z x).neg) :=
  have i := h.snd (h.identity (c.prod nat))
  (h.intCases (h.negOfNat i) (h.ofNat (h.natSucc i)) hz).congr (fun x =>
    Int.rec (motive := fun z => Eq (Int.rec (motive := fun _ => Int) (fun n => Int.negOfNat n)
      (fun n => Int.ofNat n.succ) z) z.neg) (fun _ => rfl) (fun _ => rfl) (z x))

section

variable {y z : X → Int} (hy : Computable C c int y) (hz : Computable C c int z)
include hy hz

/-- An operation on integers that is given by four operations on natural numbers, one for each pair
of signs, is computable. -/
private theorem byParts {op : Int → Int → Int} {p q r s : Prod Nat Nat → Int}
    (hp : Computable C (nat.prod nat) int p) (hq : Computable C (nat.prod nat) int q)
    (hr : Computable C (nat.prod nat) int r) (hs : Computable C (nat.prod nat) int s)
    (ep : ∀ m n, Eq (p (Prod.mk m n)) (op (Int.ofNat m) (Int.ofNat n)))
    (eq : ∀ m n, Eq (q (Prod.mk m n)) (op (Int.ofNat m) (Int.negSucc n)))
    (er : ∀ m n, Eq (r (Prod.mk m n)) (op (Int.negSucc m) (Int.ofNat n)))
    (es : ∀ m n, Eq (s (Prod.mk m n)) (op (Int.negSucc m) (Int.negSucc n))) :
    Computable C c int (fun x => op (y x) (z x)) :=
  have i := h.identity ((c.prod nat).prod nat)
  have args := h.prodMk (h.snd (h.fst i)) (h.snd i)
  have hz' := h.compose hz (h.fst (h.identity (c.prod nat)))
  (h.intCases
    (h.intCases (h.compose hp args) (h.compose hq args) hz')
    (h.intCases (h.compose hr args) (h.compose hs args) hz') hy).congr (fun x =>
    Int.rec (motive := fun a => Eq (Int.rec (motive := fun _ => Int)
        (fun m => Int.rec (motive := fun _ => Int) (fun n => p (Prod.mk m n))
          (fun n => q (Prod.mk m n)) (z x))
        (fun m => Int.rec (motive := fun _ => Int) (fun n => r (Prod.mk m n))
          (fun n => s (Prod.mk m n)) (z x)) a) (op a (z x)))
      (fun m => Int.rec (motive := fun b => Eq (Int.rec (motive := fun _ => Int)
        (fun n => p (Prod.mk m n)) (fun n => q (Prod.mk m n)) b) (op (Int.ofNat m) b))
        (ep m) (eq m) (z x))
      (fun m => Int.rec (motive := fun b => Eq (Int.rec (motive := fun _ => Int)
        (fun n => r (Prod.mk m n)) (fun n => s (Prod.mk m n)) b) (op (Int.negSucc m) b))
        (er m) (es m) (z x)) (y x))

/-- Sums of computable integers are computable. -/
theorem intAdd : Computable C c int (fun x => (y x).add (z x)) :=
  have i := h.identity (nat.prod nat)
  have a := h.fst i
  have b := h.snd i
  h.byParts hy hz (op := Int.add) (h.ofNat (h.natAdd a b)) (h.subNatNat a (h.natSucc b))
    (h.subNatNat b (h.natSucc a)) (h.negSucc (h.natSucc (h.natAdd a b)))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Products of computable integers are computable. -/
theorem intMul : Computable C c int (fun x => (y x).mul (z x)) :=
  have i := h.identity (nat.prod nat)
  have a := h.fst i
  have b := h.snd i
  h.byParts hy hz (op := Int.mul) (h.ofNat (h.natMul a b)) (h.negOfNat (h.natMul a (h.natSucc b)))
    (h.negOfNat (h.natMul (h.natSucc a) b)) (h.ofNat (h.natMul (h.natSucc a) (h.natSucc b)))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Differences of computable integers are computable. -/
theorem intSub : Computable C c int (fun x => (y x).sub (z x)) := h.intAdd hy (h.intNeg hz)

end

end RecursionClosed

end Omega.Computability

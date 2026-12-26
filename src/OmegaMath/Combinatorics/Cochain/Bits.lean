/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Combinatorics.BooleanColoringParity

/-!
Omega original.

Finite sums over the two values of a bit. The parity of a table of bits is
additive under exclusive or and bounds the number of true entries from below.
-/

noncomputable section

@[expose] public section

namespace Omega.BinaryCochain

/-- Addition of bits, the exclusive or shared with Boolean colorings. -/
abbrev xor (a b : Bool) : Bool := BooleanColoringParity.xor a b

/-! ## Identities checked at every value of a few bits -/

/-- A test holds at both bits. -/
def every (p : Bool → Bool) : Bool := Bool.and (p .false) (p .true)

private theorem and_true (a b : Bool) (h : Eq (Bool.and a b) .true) :
    And (Eq a .true) (Eq b .true) :=
  Bool.rec (motive := fun a => Eq (Bool.and a b) .true → And (Eq a .true) (Eq b .true))
    (fun h => (Bool.ne_false_of_eq_true h rfl).elim) (fun h => And.intro rfl h) a h

/-- A test that holds at both bits holds at each bit. -/
theorem of_every (p : Bool → Bool) (h : Eq (every p) .true) (a : Bool) : Eq (p a) .true :=
  Bool.rec (motive := fun a => Eq (p a) .true) (and_true _ _ h).left (and_true _ _ h).right a

private theorem eq_of_beq (a b : Bool) : Eq (Bool.beq a b) .true → Eq a b :=
  Bool.rec (motive := fun a => Eq (Bool.beq a b) .true → Eq a b)
    (Bool.rec (motive := fun b => Eq (Bool.beq .false b) .true → Eq .false b)
      (fun _ => rfl) (fun h => (Bool.ne_false_of_eq_true h rfl).elim) b)
    (Bool.rec (motive := fun b => Eq (Bool.beq .true b) .true → Eq .true b)
      (fun h => (Bool.ne_false_of_eq_true h rfl).elim) (fun _ => rfl) b) a

/-- Two bit functions of one variable agree at both values. -/
def agree1 (s t : Bool → Bool) : Bool := every (fun a => Bool.beq (s a) (t a))

/-- Two bit functions of two variables agree at all four values. -/
def agree2 (s t : Bool → Bool → Bool) : Bool := every (fun a => agree1 (s a) (t a))

/-- Two bit functions of three variables agree at all eight values. -/
def agree3 (s t : Bool → Bool → Bool → Bool) : Bool := every (fun a => agree2 (s a) (t a))

/-- Two bit functions of four variables agree at all sixteen values. -/
def agree4 (s t : Bool → Bool → Bool → Bool → Bool) : Bool :=
  every (fun a => agree3 (s a) (t a))

/-- Two bit functions of six variables agree at all sixty-four values. -/
def agree6 (s t : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  every (fun a => every (fun b => agree4 (s a b) (t a b)))

/-- An identity between functions of one bit follows from its two instances. -/
theorem identity1 (s t : Bool → Bool) (h : Eq (agree1 s t) .true) (a : Bool) :
    Eq (s a) (t a) :=
  eq_of_beq _ _ (of_every _ h a)

/-- An identity between functions of two bits follows from its four instances. -/
theorem identity2 (s t : Bool → Bool → Bool) (h : Eq (agree2 s t) .true) (a b : Bool) :
    Eq (s a b) (t a b) :=
  identity1 (s a) (t a) (of_every (fun a => agree1 (s a) (t a)) h a) b

/-- An identity between functions of three bits follows from its eight instances. -/
theorem identity3 (s t : Bool → Bool → Bool → Bool) (h : Eq (agree3 s t) .true)
    (a b c : Bool) : Eq (s a b c) (t a b c) :=
  identity2 (s a) (t a) (of_every (fun a => agree2 (s a) (t a)) h a) b c

/-- An identity between functions of four bits follows from its sixteen instances. -/
theorem identity4 (s t : Bool → Bool → Bool → Bool → Bool) (h : Eq (agree4 s t) .true)
    (a b c d : Bool) : Eq (s a b c d) (t a b c d) :=
  identity3 (s a) (t a) (of_every (fun a => agree3 (s a) (t a)) h a) b c d

/-- An identity between functions of six bits follows from its sixty-four instances. -/
theorem identity6 (s t : Bool → Bool → Bool → Bool → Bool → Bool → Bool)
    (h : Eq (agree6 s t) .true) (a b c d e f : Bool) :
    Eq (s a b c d e f) (t a b c d e f) :=
  identity4 (s a b) (t a b) (of_every (fun b => agree4 (s a b) (t a b))
    (of_every (fun a => every (fun b => agree4 (s a b) (t a b))) h a) b) c d e f

/-! ## Exclusive or -/

/-- Exclusive or is commutative. -/
theorem xor_comm (a b : Bool) : Eq (xor a b) (xor b a) :=
  identity2 (fun a b => xor a b) (fun a b => xor b a) rfl a b

/-- Exclusive or is associative. -/
theorem xor_assoc (a b c : Bool) : Eq (xor (xor a b) c) (xor a (xor b c)) :=
  identity3 (fun a b c => xor (xor a b) c) (fun a b c => xor a (xor b c)) rfl a b c

/-- Every bit cancels itself. -/
theorem xor_self (a : Bool) : Eq (xor a a) .false :=
  identity1 (fun a => xor a a) (fun _ => .false) rfl a

/-- Adding the same bit twice changes nothing. -/
theorem xor_twice (a b : Bool) : Eq (xor (xor a b) b) a :=
  identity2 (fun a b => xor (xor a b) b) (fun a _ => a) rfl a b

/-- The inner terms of a double exclusive or may be exchanged. -/
theorem xor_interchange (a b c d : Bool) :
    Eq (xor (xor a b) (xor c d)) (xor (xor a c) (xor b d)) :=
  identity4 (fun a b c d => xor (xor a b) (xor c d))
    (fun a b c d => xor (xor a c) (xor b d)) rfl a b c d

/-- Exclusive or respects equality in both arguments. -/
theorem xor_congr {a b c d : Bool} (h : Eq a b) (k : Eq c d) : Eq (xor a c) (xor b d) :=
  (congrArg (fun a => xor a c) h).trans (congrArg (xor b) k)

/-- Adding false on the left changes nothing. -/
theorem xor_false_left (a : Bool) : Eq (xor .false a) a :=
  identity1 (fun a => xor .false a) (fun a => a) rfl a

/-- Two bits are equal exactly when their exclusive or is false. -/
theorem xor_eq_false_iff (a b : Bool) : Iff (Eq (xor a b) .false) (Eq a b) :=
  Iff.intro
    (fun h => (xor_twice a b).symm.trans ((congrArg (fun x => xor x b) h).trans
      (xor_false_left b)))
    (fun h => (congrArg (fun x => xor x b) h).trans (xor_self b))

/-- A bit equals the opposite of another exactly when their exclusive or is true. -/
theorem xor_eq_true_iff (a b : Bool) : Iff (Eq (xor a b) .true) (Eq a b.not) :=
  have opposite : Eq (xor a b.not) (xor a b).not :=
    identity2 (fun a b => xor a b.not) (fun a b => (xor a b).not) rfl a b
  Iff.intro
    (fun h => (xor_eq_false_iff a b.not).mp (opposite.trans (congrArg Bool.not h)))
    (fun h => (congrArg (fun a => xor a b) h).trans
      (identity1 (fun b => xor b.not b) (fun _ => .true) rfl b))

/-- A conjunction of bits is true exactly when both bits are. -/
theorem and_eq_true_iff (a b : Bool) :
    Iff (Eq (Bool.and a b) .true) (And (Eq a .true) (Eq b .true)) :=
  Iff.intro (and_true a b) (fun h =>
    (congrArg (fun a => Bool.and a b) h.left).trans h.right)

/-- Two bits are equal when one is true exactly when the other is. -/
theorem eq_of_true_iff (a b : Bool) (h : Iff (Eq a .true) (Eq b .true)) : Eq a b :=
  Bool.rec (motive := fun a => Iff (Eq a .true) (Eq b .true) → Eq a b)
    (fun h => (Bool.eq_false_of_ne_true
      (fun isTrue => Bool.ne_false_of_eq_true (h.mpr isTrue) rfl)).symm)
    (fun h => (h.mp rfl).symm) a h

/-! ## Parity of tables of bits -/

/-- The parity of the two values of a function of one bit. -/
def parity1 (u : Bool → Bool) : Bool := xor (u .false) (u .true)

/-- The parity of the four values of a function of two bits. -/
def parity2 (u : Bool → Bool → Bool) : Bool := parity1 (fun a => parity1 (u a))

/-- The parity of the eight values of a function of three bits. -/
def parity3 (u : Bool → Bool → Bool → Bool) : Bool := parity1 (fun a => parity2 (u a))

/-- The parity of the sixteen values of a function of four bits. -/
def parity4 (u : Bool → Bool → Bool → Bool → Bool) : Bool := parity1 (fun a => parity3 (u a))

/-- Equal functions of one bit have equal parity. -/
theorem parity1_congr {u v : Bool → Bool} (h : ∀ a, Eq (u a) (v a)) :
    Eq (parity1 u) (parity1 v) :=
  xor_congr (h .false) (h .true)

/-- Equal functions of two bits have equal parity. -/
theorem parity2_congr {u v : Bool → Bool → Bool} (h : ∀ a b, Eq (u a b) (v a b)) :
    Eq (parity2 u) (parity2 v) :=
  parity1_congr (fun a => parity1_congr (h a))

/-- Equal functions of three bits have equal parity. -/
theorem parity3_congr {u v : Bool → Bool → Bool → Bool}
    (h : ∀ a b c, Eq (u a b c) (v a b c)) : Eq (parity3 u) (parity3 v) :=
  parity1_congr (fun a => parity2_congr (h a))

/-- Equal functions of four bits have equal parity. -/
theorem parity4_congr {u v : Bool → Bool → Bool → Bool → Bool}
    (h : ∀ a b c d, Eq (u a b c d) (v a b c d)) : Eq (parity4 u) (parity4 v) :=
  parity1_congr (fun a => parity3_congr (h a))

/-- Parity over one bit is additive. -/
theorem parity1_xor (u v : Bool → Bool) :
    Eq (parity1 (fun a => xor (u a) (v a))) (xor (parity1 u) (parity1 v)) :=
  xor_interchange (u .false) (v .false) (u .true) (v .true)

/-- Parity over two bits is additive. -/
theorem parity2_xor (u v : Bool → Bool → Bool) :
    Eq (parity2 (fun a b => xor (u a b) (v a b))) (xor (parity2 u) (parity2 v)) :=
  (parity1_congr (fun a => parity1_xor (u a) (v a))).trans (parity1_xor _ _)

/-- Parity over three bits is additive. -/
theorem parity3_xor (u v : Bool → Bool → Bool → Bool) :
    Eq (parity3 (fun a b c => xor (u a b c) (v a b c))) (xor (parity3 u) (parity3 v)) :=
  (parity1_congr (fun a => parity2_xor (u a) (v a))).trans (parity1_xor _ _)

/-- A table whose two rows agree has even parity. -/
theorem parity2_rows (s : Bool → Bool) : Eq (parity2 (fun _ b => s b)) .false :=
  xor_self (parity1 s)

/-- A table whose two columns agree has even parity. -/
theorem parity2_columns (s : Bool → Bool) : Eq (parity2 (fun a _ => s a)) .false :=
  xor_congr (xor_self (s .false)) (xor_self (s .true))

/-- A table of eight bits that ignores its first index has even parity. -/
theorem parity3_ignores_first (s : Bool → Bool → Bool) :
    Eq (parity3 (fun _ b c => s b c)) .false :=
  xor_self (parity2 s)

/-- A table of eight bits that ignores its second index has even parity. -/
theorem parity3_ignores_second (s : Bool → Bool → Bool) :
    Eq (parity3 (fun a _ c => s a c)) .false :=
  xor_congr (parity2_rows (s .false)) (parity2_rows (s .true))

/-- A table of eight bits that ignores its third index has even parity. -/
theorem parity3_ignores_third (s : Bool → Bool → Bool) :
    Eq (parity3 (fun a b _ => s a b)) .false :=
  xor_congr (parity2_columns (s .false)) (parity2_columns (s .true))

private theorem true_ne_false : Not (Eq Bool.true Bool.false) :=
  fun h => Bool.ne_false_of_eq_true rfl h

/-- A table of four bits that is false away from one entry has the parity of that entry. -/
theorem parity2_single (u : Bool → Bool → Bool) (x y : Bool)
    (off : ∀ a b, Not (And (Eq a x) (Eq b y)) → Eq (u a b) .false) :
    Eq (parity2 u) (u x y) :=
  let P (x y : Bool) : Prop :=
    (∀ a b, Not (And (Eq a x) (Eq b y)) → Eq (u a b) .false) → Eq (parity2 u) (u x y)
  Bool.rec (motive := fun x => P x y)
    (Bool.rec (motive := P .false)
      (fun off => xor_congr
        (congrArg (xor (u .false .false)) (off .false .true (fun h => true_ne_false h.right)))
        (xor_congr (off .true .false (fun h => true_ne_false h.left))
          (off .true .true (fun h => true_ne_false h.left))))
      (fun off => (xor_congr
        (xor_congr (off .false .false (fun h => true_ne_false h.right.symm)) rfl)
        (xor_congr (off .true .false (fun h => true_ne_false h.left))
          (off .true .true (fun h => true_ne_false h.left)))).trans (xor_false_left _)) y)
    (Bool.rec (motive := P .true)
      (fun off => (xor_congr
        (xor_congr (off .false .false (fun h => true_ne_false h.left.symm))
          (off .false .true (fun h => true_ne_false h.left.symm)))
        (congrArg (xor (u .true .false))
          (off .true .true (fun h => true_ne_false h.right)))).trans (xor_false_left _))
      (fun off => (xor_congr
        (xor_congr (off .false .false (fun h => true_ne_false h.left.symm))
          (off .false .true (fun h => true_ne_false h.left.symm)))
        (xor_congr (off .true .false (fun h => true_ne_false h.right.symm)) rfl)).trans
        ((xor_false_left _).trans (xor_false_left _))) y) x off

/-! ## Numbers of true entries -/

/-- The number 1 for true and 0 for false. -/
def bit (b : Bool) : Nat := Bool.rec .zero (.succ .zero) b

/-- The sum of the two values of a function of one bit. -/
def sum (f : Bool → Nat) : Nat := Nat.add (f .false) (f .true)

/-- The number of true values of a function of one bit. -/
def count1 (u : Bool → Bool) : Nat := sum (fun a => bit (u a))

/-- The number of true values of a function of two bits. -/
def count2 (u : Bool → Bool → Bool) : Nat := sum (fun a => count1 (u a))

/-- The number of true values of a function of three bits. -/
def count3 (u : Bool → Bool → Bool → Bool) : Nat := sum (fun a => count2 (u a))

/-- The number of true values of a function of four bits. -/
def count4 (u : Bool → Bool → Bool → Bool → Bool) : Nat := sum (fun a => count3 (u a))

/-- Equal functions have equal sums. -/
theorem sum_congr {f g : Bool → Nat} (h : ∀ a, Eq (f a) (g a)) : Eq (sum f) (sum g) :=
  (congrArg (fun n => Nat.add n (f .true)) (h .false)).trans
    (congrArg (Nat.add (g .false)) (h .true))

/-- Equal functions of two bits have equally many true values. -/
theorem count2_congr {u v : Bool → Bool → Bool} (h : ∀ a b, Eq (u a b) (v a b)) :
    Eq (count2 u) (count2 v) :=
  sum_congr (fun a => sum_congr (fun b => congrArg bit (h a b)))

/-- Equal functions of three bits have equally many true values. -/
theorem count3_congr {u v : Bool → Bool → Bool → Bool}
    (h : ∀ a b c, Eq (u a b c) (v a b c)) : Eq (count3 u) (count3 v) :=
  sum_congr (fun a => count2_congr (h a))

/-- Equal functions of four bits have equally many true values. -/
theorem count4_congr {u v : Bool → Bool → Bool → Bool → Bool}
    (h : ∀ a b c d, Eq (u a b c d) (v a b c d)) : Eq (count4 u) (count4 v) :=
  sum_congr (fun a => count3_congr (h a))

/-- A sum is monotone in its terms. -/
theorem sum_le {f g : Bool → Nat} (h : ∀ a, Nat.le (f a) (g a)) :
    Nat.le (sum f) (sum g) :=
  Nat.add_le_add (h .false) (h .true)

/-- The sum of two functions is the sum of their sums. -/
theorem sum_add (f g : Bool → Nat) :
    Eq (sum (fun a => Nat.add (f a) (g a))) (Nat.add (sum f) (sum g)) :=
  Nat.add_add_add_comm (f .false) (g .false) (f .true) (g .true)

/-- The exclusive or of two bits is at most their sum. -/
theorem bit_xor_le (a b : Bool) : Nat.le (bit (xor a b)) (Nat.add (bit a) (bit b)) :=
  Nat.le_of_ble_eq_true (identity2
    (fun a b => Nat.ble (bit (xor a b)) (Nat.add (bit a) (bit b))) (fun _ _ => .true) rfl a b)

private theorem sum_le_add {f g h : Bool → Nat}
    (bound : ∀ a, Nat.le (f a) (Nat.add (g a) (h a))) :
    Nat.le (sum f) (Nat.add (sum g) (sum h)) :=
  Eq.subst (motive := fun n => Nat.le (sum f) n) (sum_add g h) (sum_le bound)

/-- The true entries of an exclusive or of two-bit tables are at most those of both tables. -/
theorem count2_xor_le (u v : Bool → Bool → Bool) :
    Nat.le (count2 (fun a b => xor (u a b) (v a b))) (Nat.add (count2 u) (count2 v)) :=
  sum_le_add (fun a => sum_le_add (fun b => bit_xor_le (u a b) (v a b)))

/-- The true entries of an exclusive or of three-bit tables are at most those of both tables. -/
theorem count3_xor_le (u v : Bool → Bool → Bool → Bool) :
    Nat.le (count3 (fun a b c => xor (u a b c) (v a b c))) (Nat.add (count3 u) (count3 v)) :=
  sum_le_add (fun a => count2_xor_le (u a) (v a))

/-- A table of four bits with odd parity has a true entry. -/
theorem parity2_le_count2 (u : Bool → Bool → Bool) :
    Nat.le (bit (parity2 u)) (count2 u) :=
  Nat.le_trans (bit_xor_le _ _) (sum_le (fun a => bit_xor_le (u a .false) (u a .true)))

/-- A table of eight bits with odd parity has a true entry. -/
theorem parity3_le_count3 (u : Bool → Bool → Bool → Bool) :
    Nat.le (bit (parity3 u)) (count3 u) :=
  Nat.le_trans (bit_xor_le _ _) (sum_le (fun a => parity2_le_count2 (u a)))

/-! ## Parity and the number of true entries -/

/-- True exactly for the odd natural numbers. -/
def odd (n : Nat) : Bool := Nat.rec .false (fun _ p => p.not) n

/-- The parity of a sum of natural numbers is the exclusive or of the parities. -/
theorem odd_add (m n : Nat) : Eq (odd (Nat.add m n)) (xor (odd m) (odd n)) :=
  Nat.rec (motive := fun n => Eq (odd (Nat.add m n)) (xor (odd m) (odd n))) rfl
    (fun n ih => (congrArg Bool.not ih).trans
      (identity2 (fun x y => (xor x y).not) (fun x y => xor x y.not) rfl (odd m) (odd n))) n

/-- A natural number is not odd exactly when it is twice a natural number. -/
theorem odd_eq_false_iff (n : Nat) :
    Iff (Eq (odd n) .false) (Exists (fun k => Eq n (Nat.add k k))) :=
  have split : Exists (fun k => Eq n (Nat.add (Nat.add k k) (bit (odd n)))) :=
    Nat.rec (motive := fun n => Exists (fun k => Eq n (Nat.add (Nat.add k k) (bit (odd n)))))
      (Exists.intro Nat.zero rfl)
      (fun n ih => ih.elim (fun k equal =>
        Bool.rec (motive := fun p => Eq n (Nat.add (Nat.add k k) (bit p)) →
            Exists (fun l => Eq n.succ (Nat.add (Nat.add l l) (bit p.not))))
          (fun equal => Exists.intro k (congrArg Nat.succ equal))
          (fun equal => Exists.intro k.succ ((congrArg Nat.succ equal).trans
            (congrArg Nat.succ (Nat.succ_add k k)).symm))
          (odd n) equal)) n
  Iff.intro
    (fun even => split.elim (fun k equal => Exists.intro k
      (equal.trans (congrArg (fun p => Nat.add (Nat.add k k) (bit p)) even))))
    (fun found => found.elim (fun k equal =>
      (congrArg odd equal).trans ((odd_add k k).trans (xor_self (odd k)))))

private theorem odd_bit (b : Bool) : Eq (odd (bit b)) b :=
  identity1 (fun b => odd (bit b)) (fun b => b) rfl b

private theorem odd_sum (f : Bool → Nat) : Eq (odd (sum f)) (parity1 (fun a => odd (f a))) :=
  odd_add (f .false) (f .true)

/-- The parity of a table of eight bits is that of its number of true entries. -/
theorem odd_count3 (u : Bool → Bool → Bool → Bool) : Eq (odd (count3 u)) (parity3 u) :=
  (odd_sum _).trans (parity1_congr (fun a => (odd_sum _).trans (parity1_congr (fun b =>
    (odd_sum _).trans (parity1_congr (fun c => odd_bit (u a b c)))))))

/-- The parity of a table of sixteen bits is that of its number of true entries. -/
theorem odd_count4 (u : Bool → Bool → Bool → Bool → Bool) :
    Eq (odd (count4 u)) (parity4 u) :=
  (odd_sum _).trans (parity1_congr (fun a => odd_count3 (u a)))

/-- A table of eight bits has parity zero exactly when its number of true entries is twice a
natural number. -/
theorem parity3_eq_false_iff (u : Bool → Bool → Bool → Bool) :
    Iff (Eq (parity3 u) .false) (Exists (fun k => Eq (count3 u) (Nat.add k k))) :=
  Eq.subst (motive := fun p => Iff (Eq p .false)
    (Exists (fun k => Eq (count3 u) (Nat.add k k)))) (odd_count3 u) (odd_eq_false_iff _)

/-- A table of sixteen bits has parity zero exactly when its number of true entries is twice
a natural number. -/
theorem parity4_eq_false_iff (u : Bool → Bool → Bool → Bool → Bool) :
    Iff (Eq (parity4 u) .false) (Exists (fun k => Eq (count4 u) (Nat.add k k))) :=
  Eq.subst (motive := fun p => Iff (Eq p .false)
    (Exists (fun k => Eq (count4 u) (Nat.add k k)))) (odd_count4 u) (odd_eq_false_iff _)

/-! ## Collapsing a table to one of its two layers -/

/-- One of two layers carries at most half of the total. -/
theorem lighter_layer (f : Bool → Nat) :
    Exists (fun a => Nat.le (Nat.add (f a) (f a)) (sum f)) :=
  (Nat.le_total (f .false) (f .true)).elim
    (fun h => Exists.intro .false (Nat.add_le_add_left h (f .false)))
    (fun h => Exists.intro .true (Nat.add_le_add_right h (f .true)))

/-- The sum of two layers, added to one layer, gives the other. -/
theorem other_layer (p : Bool → Bool) (a : Bool) :
    Eq (xor (xor (p .false) (p .true)) (p a)) (p a.not) :=
  Bool.rec
    (identity2 (fun x y => xor (xor x y) x) (fun _ y => y) rfl (p .false) (p .true))
    (xor_twice (p .false) (p .true)) a

/-- A table placed on the layer opposite `a` keeps its number of true values. -/
theorem count2_layer (a : Bool) (u : Bool → Bool) :
    Eq (count2 (fun a' b => Bool.and (xor a' a) (u b))) (count1 u) :=
  Bool.rec (Nat.zero_add (count1 u)) rfl a

/-- A table of four bits placed on the layer opposite `a` keeps its number of true values. -/
theorem count3_layer (a : Bool) (u : Bool → Bool → Bool) :
    Eq (count3 (fun a' b c => Bool.and (xor a' a) (u b c))) (count2 u) :=
  Bool.rec (Nat.zero_add (count2 u)) rfl a

end Omega.BinaryCochain

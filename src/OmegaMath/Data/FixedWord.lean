/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.Nat.Lemmas
public import OmegaInit.Data.Nat.Div.Basic

/-!
Omega original.

Binary words of a fixed width, highest bit first: addition and subtraction modulo a power of
two by carry and borrow recursion, bitwise exclusive-or, and sums over all words of a width.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- Binary words of width `m`; a word of width `m + 1` is its highest bit and a word of
width `m`. -/
def FixedWord (m : Nat) : Type :=
  Nat.rec (motive := fun _ => Type) PUnit (fun _ words => Prod Bool words) m

namespace FixedWord

/-- The only word of width zero. -/
def empty : FixedWord Nat.zero := PUnit.unit

/-- Put a new highest bit in front of a word. -/
def cons {m : Nat} (a : Bool) (x : FixedWord m) : FixedWord m.succ := Prod.mk a x

/-- The highest bit of a word. -/
def top {m : Nat} (x : FixedWord m.succ) : Bool := Prod.fst x

/-- The word without its highest bit. -/
def low {m : Nat} (x : FixedWord m.succ) : FixedWord m := Prod.snd x

/-- Exclusive or of two bits. -/
def bitXor (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b (Bool.not b) a

/-- The carry out of adding the bits `a`, `b` and the carry `c`. -/
def carryBit (a b c : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.and b c) (Bool.or b c) a

/-- The borrow out of subtracting the bit `b` and the borrow `c` from the bit `a`. -/
def borrowBit (a b c : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.or b c) (Bool.and b c) a

/-- Process two words from the lowest bit up, with `next` giving the bit passed to the next
position; the result is the bit passed out at the top and the word of result bits. -/
def ripple (next : Bool → Bool → Bool → Bool) (m : Nat) :
    FixedWord m → FixedWord m → Prod Bool (FixedWord m) :=
  Nat.rec (motive := fun m => FixedWord m → FixedWord m → Prod Bool (FixedWord m))
    (fun _ _ => Prod.mk Bool.false empty)
    (fun _ previous x y =>
      Prod.mk (next (top x) (top y) (previous (low x) (low y)).fst)
        (cons (bitXor (bitXor (top x) (top y)) (previous (low x) (low y)).fst)
          (previous (low x) (low y)).snd)) m

/-- The carry out of the highest position of the sum of two words. -/
def carry {m : Nat} (x y : FixedWord m) : Bool := (ripple carryBit m x y).fst

/-- The borrow out of the highest position of the difference of two words. -/
def borrow {m : Nat} (x y : FixedWord m) : Bool := (ripple borrowBit m x y).fst

/-- The sum of two words, dropping the final carry. -/
def add {m : Nat} (x y : FixedWord m) : FixedWord m := (ripple carryBit m x y).snd

/-- The difference of two words, dropping the final borrow. -/
def sub {m : Nat} (x y : FixedWord m) : FixedWord m := (ripple borrowBit m x y).snd

/-- The bitwise exclusive or of two words. -/
def xor {m : Nat} : FixedWord m → FixedWord m → FixedWord m :=
  Nat.rec (motive := fun m => FixedWord m → FixedWord m → FixedWord m) (fun _ _ => empty)
    (fun _ previous x y => cons (bitXor (top x) (top y)) (previous (low x) (low y))) m

/-- The number zero or one named by a bit. -/
def bitValue (a : Bool) : Nat := Bool.rec (motive := fun _ => Nat) Nat.zero Nat.zero.succ a

/-- The natural number written by a word in binary. -/
def value {m : Nat} : FixedWord m → Nat :=
  Nat.rec (motive := fun m => FixedWord m → Nat) (fun _ => Nat.zero)
    (fun m previous x => (previous (low x)).add ((Nat.pow 2 m).mul (bitValue (top x)))) m

/-- Compare two words bit by bit. -/
def same {m : Nat} : FixedWord m → FixedWord m → Bool :=
  Nat.rec (motive := fun m => FixedWord m → FixedWord m → Bool) (fun _ _ => Bool.true)
    (fun _ previous x y =>
      Bool.and (previous (low x) (low y)) (Bool.not (bitXor (top x) (top y)))) m

/-- The sum of a function over all words of width `m`, by recursion on the highest bit. -/
def sum (m : Nat) : (FixedWord m → Nat) → Nat :=
  Nat.rec (motive := fun m => (FixedWord m → Nat) → Nat) (fun f => f empty)
    (fun _ previous f => previous (fun x => (f (cons Bool.false x)).add (f (cons Bool.true x)))) m

/-- Test whether a Boolean function is true at all words of width `m`. -/
def all (m : Nat) : (FixedWord m → Bool) → Bool :=
  Nat.rec (motive := fun m => (FixedWord m → Bool) → Bool) (fun p => p empty)
    (fun _ previous p =>
      previous (fun x => Bool.and (p (cons Bool.false x)) (p (cons Bool.true x)))) m

/-! ### Bits -/

/-- Both parts of a true conjunction of bits are true. -/
theorem both_of_and {a b : Bool} (h : Eq (Bool.and a b) Bool.true) :
    And (Eq a Bool.true) (Eq b Bool.true) :=
  Bool.rec (motive := fun a =>
      Eq (Bool.and a b) Bool.true → And (Eq a Bool.true) (Eq b Bool.true))
    (fun h => (Bool.ne_true_of_eq_false rfl h).elim) (fun h => And.intro rfl h) a h

/-- A bit is never equal to its own negation. -/
theorem bit_ne {a : Bool} (h : Eq a (Bool.not a)) : False :=
  Bool.rec (motive := fun a => Eq a (Bool.not a) → False)
    (fun h => Bool.ne_true_of_eq_false rfl h) (fun h => Bool.ne_true_of_eq_false rfl h.symm) a h

/-- Two bits whose exclusive or is false are equal. -/
theorem eq_of_not_xor {a b : Bool} (h : Eq (Bool.not (bitXor a b)) Bool.true) : Eq a b :=
  Bool.rec (motive := fun a => Eq (Bool.not (bitXor a b)) Bool.true → Eq a b)
    (Bool.rec (motive := fun b => Eq (Bool.not (bitXor Bool.false b)) Bool.true → Eq Bool.false b)
      (fun _ => rfl) (fun h => h) b)
    (Bool.rec (motive := fun b => Eq (Bool.not (bitXor Bool.true b)) Bool.true → Eq Bool.true b)
      (fun h => h.symm) (fun _ => rfl) b) a h

/-- A Boolean test that succeeds on all words holds at every word. -/
theorem all_apply (m : Nat) : ∀ {p : FixedWord m → Bool}, Eq (all m p) Bool.true →
    ∀ x, Eq (p x) Bool.true :=
  Nat.rec (motive := fun m => ∀ {p : FixedWord m → Bool}, Eq (all m p) Bool.true →
      ∀ x, Eq (p x) Bool.true)
    (fun h _ => h)
    (fun _ ih p h x =>
      Bool.rec (motive := fun a => Eq (p (cons a (low x))) Bool.true)
        (both_of_and (ih h (low x))).left (both_of_and (ih h (low x))).right (top x)) m

/-! ### Comparison -/

/-- Every word is the same as itself. -/
theorem same_refl {m : Nat} : ∀ x : FixedWord m, Eq (same x x) Bool.true :=
  Nat.rec (motive := fun m => ∀ x : FixedWord m, Eq (same x x) Bool.true) (fun _ => rfl)
    (fun _ ih x =>
      (congrArg (fun b => Bool.and b (Bool.not (bitXor (top x) (top x)))) (ih (low x))).trans
        (Bool.rec (motive := fun a => Eq (Bool.not (bitXor a a)) Bool.true) rfl rfl (top x))) m

/-- The bitwise comparison decides equality of words. -/
theorem same_iff {m : Nat} : ∀ x y : FixedWord m, Iff (Eq (same x y) Bool.true) (Eq x y) :=
  fun x y => Iff.intro
    (Nat.rec (motive := fun m => ∀ x y : FixedWord m, Eq (same x y) Bool.true → Eq x y)
      (fun _ _ _ => rfl)
      (fun _ ih x y h =>
        (congrArg (fun a => cons a (low x)) (eq_of_not_xor (both_of_and h).right)).trans
          (congrArg (cons (top y)) (ih (low x) (low y) (both_of_and h).left))) m x y)
    (fun h => Eq.subst (motive := fun y => Eq (same x y) Bool.true) h (same_refl x))

/-! ### Arithmetic modulo a power of two -/

private theorem remainder_unique {d r s : Nat} (hr : Nat.lt r d) (hs : Nat.lt s d) :
    ∀ q c, Eq (r.add (d.mul q)) (s.add (d.mul c)) → Eq r s :=
  have low : ∀ {r s : Nat}, Nat.lt r d → ∀ c, Eq r (s.add (d.mul (Nat.succ c))) → False :=
    fun hr c h => Nat.not_le_of_lt hr (Nat.le.intro
      ((Nat.add_comm d _).trans ((Nat.add_assoc _ (d.mul c) d).trans h.symm)))
  Nat.rec (motive := fun q => ∀ c, Eq (r.add (d.mul q)) (s.add (d.mul c)) → Eq r s)
    (Nat.rec (motive := fun c => Eq (r.add (d.mul Nat.zero)) (s.add (d.mul c)) → Eq r s)
      (fun h => h) (fun c _ h => (low hr c h).elim))
    (fun q ih => Nat.rec
      (motive := fun c => Eq (r.add (d.mul (Nat.succ q))) (s.add (d.mul c)) → Eq r s)
      (fun h => (low hs q h.symm).elim)
      (fun c _ h => ih c (Nat.add_right_cancel (m := d)
        ((Nat.add_assoc r (d.mul q) d).trans (h.trans (Nat.add_assoc s (d.mul c) d).symm)))))

private theorem eq_mod {d r c n : Nat} (hr : Nat.lt r d) (h : Eq (r.add (d.mul c)) n) :
    Eq r (Nat.mod n d) :=
  remainder_unique hr (Nat.mod_lt n (Nat.lt_of_le_of_lt (Nat.zero_le r) hr)) c (Nat.div n d)
    (h.trans (Nat.mod_add_div n d).symm)

/-- A word of width `m` writes a number below `2 ^ m`. -/
theorem value_lt {m : Nat} : ∀ x : FixedWord m, Nat.lt (value x) (Nat.pow 2 m) :=
  Nat.rec (motive := fun m => ∀ x : FixedWord m, Nat.lt (value x) (Nat.pow 2 m))
    (fun _ => Nat.le_refl _)
    (fun m ih x =>
      Eq.subst (motive := Nat.lt (value x)) (Nat.mul_two (Nat.pow 2 m)).symm
        (Bool.rec (motive := fun a => Nat.lt ((value (low x)).add ((Nat.pow 2 m).mul (bitValue a)))
            ((Nat.pow 2 m).add (Nat.pow 2 m)))
          (Nat.lt_of_lt_of_le (ih (low x)) (Nat.le_add_right _ _))
          (Eq.subst (motive := fun n => Nat.lt ((value (low x)).add n)
              ((Nat.pow 2 m).add (Nat.pow 2 m))) (Nat.mul_one (Nat.pow 2 m)).symm
            (Nat.add_lt_add_right (ih (low x)) (Nat.pow 2 m)))
          (top x))) m

private theorem carry_bits (a b c : Bool) :
    Eq ((bitValue (bitXor (bitXor a b) c)).add (Nat.mul 2 (bitValue (carryBit a b c))))
      (((bitValue a).add (bitValue b)).add (bitValue c)) :=
  Bool.rec
    (motive := fun a =>
      Eq ((bitValue (bitXor (bitXor a b) c)).add (Nat.mul 2 (bitValue (carryBit a b c))))
        (((bitValue a).add (bitValue b)).add (bitValue c)))
    (Bool.rec (Bool.rec rfl rfl c) (Bool.rec rfl rfl c) b)
    (Bool.rec (Bool.rec rfl rfl c) (Bool.rec rfl rfl c) b) a

private theorem borrow_bits (a b c : Bool) :
    Eq (((bitValue (bitXor (bitXor a b) c)).add (bitValue b)).add (bitValue c))
      ((bitValue a).add (Nat.mul 2 (bitValue (borrowBit a b c)))) :=
  Bool.rec
    (motive := fun a =>
      Eq (((bitValue (bitXor (bitXor a b) c)).add (bitValue b)).add (bitValue c))
        ((bitValue a).add (Nat.mul 2 (bitValue (borrowBit a b c)))))
    (Bool.rec (Bool.rec rfl rfl c) (Bool.rec rfl rfl c) b)
    (Bool.rec (Bool.rec rfl rfl c) (Bool.rec rfl rfl c) b) a

private theorem next_place (p n : Nat) :
    Eq ((Nat.mul p 2).mul n) (p.mul (Nat.mul 2 n)) := Nat.mul_assoc p 2 n

/-- Adding two words adds their numbers, up to the final carry worth `2 ^ m`. -/
theorem value_add_carry {m : Nat} : ∀ x y : FixedWord m,
    Eq ((value (add x y)).add ((Nat.pow 2 m).mul (bitValue (carry x y))))
      ((value x).add (value y)) :=
  Nat.rec (motive := fun m => ∀ x y : FixedWord m,
      Eq ((value (add x y)).add ((Nat.pow 2 m).mul (bitValue (carry x y))))
        ((value x).add (value y)))
    (fun _ _ => rfl)
    (fun m ih x y =>
      let p := Nat.pow 2 m
      let a := bitValue (top x)
      let b := bitValue (top y)
      let c := bitValue (carry (low x) (low y))
      let s := bitValue (bitXor (bitXor (top x) (top y)) (carry (low x) (low y)))
      let d := bitValue (carryBit (top x) (top y) (carry (low x) (low y)))
      let v := value (add (low x) (low y))
      have places : Eq ((p.mul s).add ((Nat.mul p 2).mul d)) ((p.mul c).add (p.mul (a.add b))) :=
        (congrArg (Nat.add (p.mul s)) (next_place p d)).trans
          ((Nat.mul_add p s (Nat.mul 2 d)).symm.trans
            ((congrArg (Nat.mul p) ((carry_bits (top x) (top y) (carry (low x) (low y))).trans
              (Nat.add_comm (a.add b) c))).trans (Nat.mul_add p c (a.add b))))
      (Nat.add_assoc v (p.mul s) ((Nat.mul p 2).mul d)).trans
        ((congrArg (Nat.add v) places).trans
          ((Nat.add_assoc v (p.mul c) (p.mul (a.add b))).symm.trans
            ((congrArg (fun n => Nat.add n (p.mul (a.add b))) (ih (low x) (low y))).trans
              ((congrArg (Nat.add ((value (low x)).add (value (low y)))) (Nat.mul_add p a b)).trans
                (Nat.add_add_add_comm (value (low x)) (value (low y)) (p.mul a) (p.mul b))))))) m

/-- Subtracting two words subtracts their numbers, up to the final borrow worth `2 ^ m`. -/
theorem value_sub_borrow {m : Nat} : ∀ x y : FixedWord m,
    Eq ((value (sub x y)).add (value y))
      ((value x).add ((Nat.pow 2 m).mul (bitValue (borrow x y)))) :=
  Nat.rec (motive := fun m => ∀ x y : FixedWord m,
      Eq ((value (sub x y)).add (value y))
        ((value x).add ((Nat.pow 2 m).mul (bitValue (borrow x y)))))
    (fun _ _ => rfl)
    (fun m ih x y =>
      let p := Nat.pow 2 m
      let a := bitValue (top x)
      let b := bitValue (top y)
      let c := bitValue (borrow (low x) (low y))
      let s := bitValue (bitXor (bitXor (top x) (top y)) (borrow (low x) (low y)))
      let d := bitValue (borrowBit (top x) (top y) (borrow (low x) (low y)))
      let v := value (sub (low x) (low y))
      have places : Eq ((p.mul c).add (p.mul (s.add b))) ((p.mul a).add ((Nat.mul p 2).mul d)) :=
        (Nat.mul_add p c (s.add b)).symm.trans
          ((congrArg (Nat.mul p) ((Nat.add_comm c (s.add b)).trans
              (borrow_bits (top x) (top y) (borrow (low x) (low y))))).trans
            ((Nat.mul_add p a (Nat.mul 2 d)).trans
              (congrArg (Nat.add (p.mul a)) (next_place p d).symm)))
      (Nat.add_add_add_comm v (p.mul s) (value (low y)) (p.mul b)).trans
        ((congrArg (Nat.add (v.add (value (low y)))) (Nat.mul_add p s b).symm).trans
          ((congrArg (fun n => Nat.add n (p.mul (s.add b))) (ih (low x) (low y))).trans
            ((Nat.add_assoc (value (low x)) (p.mul c) (p.mul (s.add b))).trans
              ((congrArg (Nat.add (value (low x))) places).trans
                (Nat.add_assoc (value (low x)) (p.mul a) ((Nat.mul p 2).mul d)).symm))))) m

/-- The sum of two words is addition modulo `2 ^ m`. -/
theorem value_add {m : Nat} (x y : FixedWord m) :
    Eq (value (add x y)) (Nat.mod ((value x).add (value y)) (Nat.pow 2 m)) :=
  eq_mod (value_lt _) (value_add_carry x y)

/-- The difference of two words is subtraction modulo `2 ^ m`. -/
theorem value_sub {m : Nat} (x y : FixedWord m) :
    Eq (value (sub x y))
      (Nat.mod ((value x).add ((Nat.pow 2 m).sub (value y))) (Nat.pow 2 m)) :=
  let p := Nat.pow 2 m
  let v := value (sub x y)
  have hy : Eq ((value y).add (p.sub (value y))) p :=
    Nat.add_sub_of_le (Nat.le_of_lt (value_lt y))
  Bool.rec (motive := fun b =>
      Eq (v.add (value y)) ((value x).add (p.mul (bitValue b))) →
        Eq v (Nat.mod ((value x).add (p.sub (value y))) p))
    (fun h => eq_mod (c := 1) (value_lt _)
      ((congrArg (Nat.add v) ((Nat.mul_one p).trans hy.symm)).trans
        ((Nat.add_assoc v (value y) (p.sub (value y))).symm.trans
          (congrArg (fun n => Nat.add n (p.sub (value y))) h))))
    (fun h => eq_mod (c := 0) (value_lt _)
      (Nat.add_right_cancel (m := value y)
        (h.trans ((congrArg (Nat.add (value x))
            ((Nat.mul_one p).trans (hy.symm.trans (Nat.add_comm _ _)))).trans
          (Nat.add_assoc (value x) (p.sub (value y)) (value y)).symm))))
    (borrow x y) (value_sub_borrow x y)

/-- Different words write different numbers. -/
theorem value_injective {m : Nat} : ∀ {x y : FixedWord m}, Eq (value x) (value y) → Eq x y :=
  Nat.rec (motive := fun m => ∀ {x y : FixedWord m}, Eq (value x) (value y) → Eq x y)
    (fun _ => rfl)
    (fun m ih x y h =>
      have lower : Eq (low x) (low y) :=
        ih (remainder_unique (value_lt _) (value_lt _) (bitValue (top x)) (bitValue (top y)) h)
      have upper : Eq (bitValue (top x)) (bitValue (top y)) :=
        Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos m) (Nat.add_left_cancel
          (h.trans (congrArg (fun z => (value z).add ((Nat.pow 2 m).mul (bitValue (top y))))
            lower.symm)))
      have bits : ∀ a b : Bool, Eq (bitValue a) (bitValue b) → Eq a b :=
        Bool.rec (motive := fun a => ∀ b, Eq (bitValue a) (bitValue b) → Eq a b)
          (Bool.rec (fun _ => rfl) (fun h => (Nat.succ_ne_zero _ h.symm).elim))
          (Bool.rec (fun h => (Nat.succ_ne_zero _ h).elim) (fun _ => rfl))
      (congrArg (fun a => cons a (low x)) (bits _ _ upper)).trans
        (congrArg (cons (top y)) lower)) m

/-- Every number below `2 ^ m` is written by a word of width `m`. -/
theorem value_surjective {m : Nat} : ∀ n, Nat.lt n (Nat.pow 2 m) →
    Exists (fun x : FixedWord m => Eq (value x) n) :=
  Nat.rec (motive := fun m => ∀ n, Nat.lt n (Nat.pow 2 m) →
      Exists (fun x : FixedWord m => Eq (value x) n))
    (fun _ h => Exists.intro empty (Nat.le_zero.mp (Nat.le_of_lt_succ h)).symm)
    (fun m ih n h =>
      let p := Nat.pow 2 m
      (Nat.lt_or_ge n p).elim
        (fun small => (ih n small).elim fun x hx => Exists.intro (cons Bool.false x) hx)
        (fun large => (ih (n.sub p) (Nat.lt_of_add_lt_add_right (n := p)
            (Eq.subst (motive := fun k => Nat.lt k (p.add p)) (Nat.sub_add_cancel large).symm
              (Eq.subst (motive := Nat.lt n) (Nat.mul_two p) h)))).elim
          fun x hx => Exists.intro (cons Bool.true x)
            ((congrArg (fun k => Nat.add k (p.mul 1)) hx).trans
              ((congrArg (Nat.add (n.sub p)) (Nat.mul_one p)).trans (Nat.sub_add_cancel large))))) m

/-! ### Sums over words -/

/-- Sums of functions that agree at every word are equal. -/
theorem sum_congr (m : Nat) : ∀ {f g : FixedWord m → Nat}, (∀ x, Eq (f x) (g x)) →
    Eq (sum m f) (sum m g) :=
  Nat.rec (motive := fun m => ∀ {f g : FixedWord m → Nat}, (∀ x, Eq (f x) (g x)) →
      Eq (sum m f) (sum m g))
    (fun h => h empty)
    (fun _ ih _ g h => ih (fun x => (congrArg (fun n => Nat.add n _) (h (cons Bool.false x))).trans
      (congrArg (Nat.add (g (cons Bool.false x))) (h (cons Bool.true x))))) m

/-- A sum is monotone in its terms. -/
theorem sum_le_sum (m : Nat) : ∀ {f g : FixedWord m → Nat}, (∀ x, Nat.le (f x) (g x)) →
    Nat.le (sum m f) (sum m g) :=
  Nat.rec (motive := fun m => ∀ {f g : FixedWord m → Nat}, (∀ x, Nat.le (f x) (g x)) →
      Nat.le (sum m f) (sum m g))
    (fun h => h empty)
    (fun _ ih _ _ h => ih (fun x => Nat.add_le_add (h (cons Bool.false x))
      (h (cons Bool.true x)))) m

/-- The sum of a termwise sum is the sum of the two sums. -/
theorem sum_add (m : Nat) : ∀ f g : FixedWord m → Nat,
    Eq (sum m (fun x => (f x).add (g x))) ((sum m f).add (sum m g)) :=
  Nat.rec (motive := fun m => ∀ f g : FixedWord m → Nat,
      Eq (sum m (fun x => (f x).add (g x))) ((sum m f).add (sum m g)))
    (fun _ _ => rfl)
    (fun m ih f g => (sum_congr m (fun x => Nat.add_add_add_comm (f (cons Bool.false x))
        (g (cons Bool.false x)) (f (cons Bool.true x)) (g (cons Bool.true x)))).trans
      (ih (fun x => (f (cons Bool.false x)).add (f (cons Bool.true x)))
        (fun x => (g (cons Bool.false x)).add (g (cons Bool.true x))))) m

/-- A constant factor can be taken out of a sum. -/
theorem sum_mul (m k : Nat) : ∀ f : FixedWord m → Nat,
    Eq (sum m (fun x => Nat.mul k (f x))) (Nat.mul k (sum m f)) :=
  Nat.rec (motive := fun m => ∀ f : FixedWord m → Nat,
      Eq (sum m (fun x => Nat.mul k (f x))) (Nat.mul k (sum m f)))
    (fun _ => rfl)
    (fun m ih f => (sum_congr m (fun x =>
        (Nat.mul_add k (f (cons Bool.false x)) (f (cons Bool.true x))).symm)).trans
      (ih (fun x => (f (cons Bool.false x)).add (f (cons Bool.true x))))) m

/-- There are `2 ^ m` words of width `m`. -/
theorem sum_const (m k : Nat) : Eq (sum m (fun _ => k)) (Nat.mul (Nat.pow 2 m) k) :=
  Nat.rec (motive := fun m => ∀ k, Eq (sum m (fun _ => k)) (Nat.mul (Nat.pow 2 m) k))
    (fun k => (Nat.one_mul k).symm)
    (fun m ih k => (ih (k.add k)).trans
      ((congrArg (Nat.mul (Nat.pow 2 m)) (Nat.two_mul k).symm).trans
        (Nat.mul_assoc (Nat.pow 2 m) 2 k).symm)) m k

/-- A sum over words visits each word exactly once: only one term equal to `x` is met. -/
theorem sum_same (m : Nat) : ∀ x : FixedWord m, Eq (sum m (fun y => bitValue (same x y))) 1 :=
  Nat.rec (motive := fun m => ∀ x : FixedWord m, Eq (sum m (fun y => bitValue (same x y))) 1)
    (fun _ => rfl)
    (fun m ih x =>
      have bits : ∀ s a : Bool, Eq
          ((bitValue (Bool.and s (Bool.not (bitXor a Bool.false)))).add
            (bitValue (Bool.and s (Bool.not (bitXor a Bool.true))))) (bitValue s) :=
        Bool.rec (motive := fun s => ∀ a : Bool, Eq
            ((bitValue (Bool.and s (Bool.not (bitXor a Bool.false)))).add
              (bitValue (Bool.and s (Bool.not (bitXor a Bool.true))))) (bitValue s))
          (Bool.rec rfl rfl) (Bool.rec rfl rfl)
      (sum_congr m (fun y => bits (same (low x) y) (top x))).trans (ih (low x))) m

/-! ### Lists in most significant bit first order -/

/-- Keep the entire width, including any leading zeros. -/
def ofList (bits : List Bool) : FixedWord bits.length :=
  List.rec (motive := fun bs => FixedWord bs.length) empty (fun b _ x => cons b x) bits

/-- Read the most significant bit first. -/
def toList {m : Nat} : FixedWord m → List Bool :=
  Nat.rec (motive := fun n => FixedWord n → List Bool) (fun _ => .nil)
    (fun _ rest x => .cons (top x) (rest (low x))) m

theorem length_toList {m : Nat} (x : FixedWord m) : Eq (toList x).length m :=
  Nat.rec (motive := fun n => ∀ x : FixedWord n, Eq (toList x).length n)
    (fun _ => rfl) (fun _ ih y => congrArg Nat.succ (ih (low y))) m x

theorem toList_ofList (bits : List Bool) : Eq (toList (ofList bits)) bits :=
  List.rec (motive := fun bs => Eq (toList (ofList bs)) bs)
    rfl (fun b _ ih => congrArg (List.cons b) ih) bits

theorem value_ofList_toList {m : Nat} (x : FixedWord m) :
    Eq (value (ofList (toList x))) (value x) :=
  Nat.rec (motive := fun n => ∀ y : FixedWord n, Eq (value (ofList (toList y))) (value y))
    (fun _ => rfl) (fun _ ih y =>
      (congrArg (fun n => n.add ((Nat.pow 2 (toList (low y)).length).mul (bitValue (top y))))
        (ih (low y))).trans (congrArg (fun n => (value (low y)).add
          ((Nat.pow 2 n).mul (bitValue (top y)))) (length_toList (low y)))) m x

/-- A list encodes a unique word when its width is fixed. -/
theorem ofList_toList {m : Nat} (x : FixedWord m) :
    Eq (Eq.rec (motive := fun n _ => FixedWord n) (ofList (toList x)) (length_toList x)) x :=
  have cast : ∀ {n k : Nat} (w : FixedWord n) (e : Eq n k),
      Eq (value (Eq.rec (motive := fun i _ => FixedWord i) w e)) (value w) :=
    fun {_ _} w e => Eq.rec (motive := fun _ h =>
      Eq (value (Eq.rec (motive := fun i _ => FixedWord i) w h)) (value w)) rfl e
  value_injective ((cast _ (length_toList x)).trans (value_ofList_toList x))

theorem list_injective {u v : List Bool} (width : Eq u.length v.length)
    (same : Eq (value (ofList u)) (value (ofList v))) : Eq u v :=
  have aux : ∀ {m n : Nat} (x : FixedWord m) (y : FixedWord n), Eq m n →
      Eq (value x) (value y) → Eq (toList x) (toList y) :=
    fun {_ _} x y e => Eq.rec (motive := fun k _ => ∀ w : FixedWord k,
      Eq (value x) (value w) → Eq (toList x) (toList w))
      (fun _ h => congrArg toList (value_injective h)) e y
  (toList_ofList u).symm.trans ((aux _ _ width same).trans (toList_ofList v))

theorem list_surjective {m n : Nat} (fits : Nat.lt n (Nat.pow 2 m)) :
    Exists (fun bits : List Bool => And (Eq bits.length m) (Eq (value (ofList bits)) n)) :=
  (value_surjective n fits).elim fun x h =>
    ⟨toList x, length_toList x, (value_ofList_toList x).trans h⟩

end FixedWord
end Omega

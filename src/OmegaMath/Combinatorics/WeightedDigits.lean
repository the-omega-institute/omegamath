/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude


public import OmegaInit.Data.Bool
public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.Int.DivMod.Lemmas
public import OmegaMath.Algebra.BigOperators.Range
public import OmegaMath.Algebra.OrderedRing.Certificate

/-!
Omega original.

Digit words with the weights `2^i (2 a i + 1)`. Replacing these weights by the ordinary weights
`2^i` and dropping a constant offset does not change which triples of words satisfy the heap
congruence modulo `2^(m + 1)`, whatever Boolean switch acts on the highest bit.
-/

noncomputable section

@[expose] public section

namespace Omega.WeightedDigits

open Omega.Polynomial

/-- The integer two. -/
def two : Int := Int.one.add Int.one

/-- The integer value of a bit. -/
def bit (b : Bool) : Int := Bool.rec (motive := fun _ => Int) Int.zero Int.one b

/-- The weight `2^i (2 a i + 1)` of the digit at position `i`. -/
def weight (a : Nat → Int) (i : Nat) : Int := (two.pow i).mul ((two.mul (a i)).add Int.one)

/-- The offset plus the weighted sum of the first `m` digits of a word. -/
def weightedValue (m : Nat) (a : Nat → Int) (c : Int) (x : Nat → Bool) : Int :=
  c.add (sumRange Int.zero Int.add (fun i => (bit (x i)).mul (weight a i)) m)

/-- A low word of digits together with a highest bit. A word of width `m` is a table whose digits at
positions `m` and above are ignored by the weighted sum. -/
abbrev LiftWord : Type := Prod (Nat → Bool) Bool

/-- The value of a lifted word after the switch `f`, read from the low word, acts on the highest
bit. -/
def switchValue (m : Nat) (a : Nat → Int) (c : Int) (f : (Nat → Bool) → Bool) (x : LiftWord) :
    Int :=
  (weightedValue m a c x.fst).add ((two.pow m).mul (bit (Bool.xor x.snd (f x.fst))))

/-- The digitwise heap operation `x xor y xor z` on lifted words. -/
def liftHeap (x y z : LiftWord) : LiftWord :=
  Prod.mk (fun i => Bool.xor (Bool.xor (x.fst i) (y.fst i)) (z.fst i))
    (Bool.xor (Bool.xor x.snd y.snd) z.snd)

/-- The heap difference `F(x) + F(z) - (F(y) + F(x xor y xor z))` of the switched value `F`. -/
def heapDifference (m : Nat) (a : Nat → Int) (c : Int) (f : (Nat → Bool) → Bool)
    (x y z : LiftWord) : Int :=
  ((switchValue m a c f x).add (switchValue m a c f z)).sub
    ((switchValue m a c f y).add (switchValue m a c f (liftHeap x y z)))

/-- The switched value respects the heap operation at a triple modulo `2^(m + 1)`: this power
divides the heap difference. -/
def SwitchAgrees (m : Nat) (a : Nat → Int) (c : Int) (f : (Nat → Bool) → Bool)
    (x y z : LiftWord) : Prop :=
  Exists fun k : Int => Eq (heapDifference m a c f x y z) ((two.pow m.succ).mul k)

/-! ### Signed sums -/

private abbrev Z : intOrdered.Laws := intOrderedLaws

private def signedSum (a e : Nat → Int) (m : Nat) : Int :=
  sumRange Int.zero Int.add (fun i => (e i).mul (weight a i)) m

private def Signed (e : Int) : Prop := Or (Eq e Int.one.neg) (Or (Eq e Int.zero) (Eq e Int.one))

private theorem one_not_even {u : Int} (h : Eq Int.one (two.mul u)) : False :=
  let vars := Variables.cons u (.nil intRing)
  have zero : intOrdered.ZeroAt vars (Expr.one.sub (Expr.two.mul e0)) := Z.zeroAt_sub h
  have twice : intOrdered.NonnegAt vars .two := Z.nonnegAt_of_pos Z.posAt_two
  Z.posAt_absurd (vars := vars) (a := .one) Z.posAt_one
    ((Int.lt_trichotomy u Int.zero).elim
      (fun k => Z.nonnegAt_of (Z.nonnegAt_add
        (Z.nonnegAt_mul twice (show intOrdered.NonnegAt vars e0.neg from
          Z.neg_nonneg (Int.le_of_lt k)))
        (Z.nonnegAt_of_zero (Z.zeroAt_mul zero Expr.one.neg))) Omega.rfl)
      (fun c => c.elim
        (fun k => Z.nonnegAt_of (Z.nonnegAt_add
          (Z.nonnegAt_mul twice (show intOrdered.NonnegAt vars e0.neg from
            Z.neg_nonneg (Int.le_of_eq k)))
          (Z.nonnegAt_of_zero (Z.zeroAt_mul zero Expr.one.neg))) Omega.rfl)
        (fun k => Z.nonnegAt_of (Z.nonnegAt_add
          (Z.nonnegAt_mul twice (Z.nonnegAt_sub (vars := vars) (a := .one) (b := e0) k))
          (Z.nonnegAt_of_zero zero)) Omega.rfl)))

private theorem signed_even {e u : Int} (s : Signed e) (h : Eq e (two.mul u)) : Eq e Int.zero :=
  s.elim
    (fun k => False.elim (one_not_even (u := u.neg)
      ((congrArg Int.neg (k.symm.trans h)).trans (Int.mul_neg two u).symm)))
    (fun k => k.elim (fun g => g) (fun g => False.elim (one_not_even (g.symm.trans h))))

/-- Separating the lowest digit leaves twice the sum of the shifted digits. -/
private theorem signedSum_succ (a e : Nat → Int) (m : Nat) :
    Eq (signedSum a e m.succ)
      (((e Nat.zero).mul ((two.mul (a Nat.zero)).add Int.one)).add
        (two.mul (signedSum (fun i => a i.succ) (fun i => e i.succ) m))) :=
  Nat.rec (motive := fun m => Eq (signedSum a e m.succ)
      (((e Nat.zero).mul ((two.mul (a Nat.zero)).add Int.one)).add
        (two.mul (signedSum (fun i => a i.succ) (fun i => e i.succ) m))))
    (Z.eval_eqv (vars := Variables.cons (e Nat.zero) (.cons (a Nat.zero) (.nil intRing)))
      (Expr.zero.add (e0.mul (Expr.one.mul ((Expr.two.mul e1).add .one))))
      ((e0.mul ((Expr.two.mul e1).add .one)).add (Expr.two.mul .zero)) Omega.rfl)
    (fun n ih =>
      let first := (e Nat.zero).mul ((two.mul (a Nat.zero)).add Int.one)
      let vars := Variables.cons first (.cons
        (signedSum (fun i => a i.succ) (fun i => e i.succ) n)
        (.cons (e n.succ) (.cons (two.pow n) (.cons (a n.succ) (.nil intRing)))))
      let odd := (Expr.two.mul e4).add .one
      (congrArg (fun s : Int => s.add ((e n.succ).mul (weight a n.succ))) ih).trans
        (Z.eval_eqv (vars := vars)
          ((e0.add (Expr.two.mul e1)).add (e2.mul ((e3.mul .two).mul odd)))
          (e0.add (Expr.two.mul (e1.add (e2.mul (e3.mul odd))))) Omega.rfl)) m

/-- Divisibility of a doubled signed sum with a top correction does not depend on the odd
multipliers of the weights. -/
private theorem divides_of_divides (m : Nat) : ∀ (a b e : Nat → Int) (t : Int),
    (∀ i, Signed (e i)) →
    (Exists fun k : Int => Eq ((two.mul (signedSum a e m)).add ((two.pow m).mul t))
      ((two.pow m.succ).mul k)) →
    Exists fun k : Int => Eq ((two.mul (signedSum b e m)).add ((two.pow m).mul t))
      ((two.pow m.succ).mul k) :=
  let P := fun (m : Nat) => ∀ (a b e : Nat → Int) (t : Int), (∀ i, Signed (e i)) →
    (Exists fun k : Int => Eq ((two.mul (signedSum a e m)).add ((two.pow m).mul t))
      ((two.pow m.succ).mul k)) →
    Exists fun k : Int => Eq ((two.mul (signedSum b e m)).add ((two.pow m).mul t))
      ((two.pow m.succ).mul k)
  Nat.rec (motive := P) (fun _ _ _ _ _ h => h)
    (fun n ih => Nat.rec (motive := fun n => P n → P n.succ)
      (fun _ a b e t _ h => h.elim fun q hq =>
        let vars := Variables.cons (e Nat.zero) (.cons (a Nat.zero) (.cons (b Nat.zero)
          (.cons t (.cons q (.nil intRing)))))
        let sum := fun x : Expr => (Expr.two.mul (Expr.zero.add (e0.mul (Expr.one.mul
          ((Expr.two.mul x).add .one))))).add ((Expr.one.mul .two).mul e3)
        let mod := (Expr.one.mul .two).mul .two
        have zero : intOrdered.ZeroAt vars ((sum e1).sub (mod.mul e4)) := Z.zeroAt_sub hq
        Exists.intro (Polynomial.eval intRing vars (e4.add (e0.mul (e2.sub e1))))
          (Z.eqv_of_zeroAt (vars := vars) (a := sum e2) (b := mod.mul (e4.add (e0.mul (e2.sub e1))))
            (Z.zeroAt_of zero Omega.rfl)))
      (fun k _ ih a b e t signed h => h.elim fun q hq =>
        let shift := fun (g : Nat → Int) (i : Nat) => g i.succ
        let inner := signedSum (shift a) (shift e) k.succ
        let vars := Variables.cons (e Nat.zero) (.cons (a Nat.zero) (.cons inner
          (.cons t (.cons q (.cons (two.pow k) (.nil intRing))))))
        let power := e5.mul .two
        let lowest := (e0.mul ((Expr.two.mul e1).add .one)).add (Expr.two.mul e2)
        have start : Eq ((two.mul (Polynomial.eval intRing vars lowest)).add
            ((two.pow k.succ.succ).mul t)) ((two.pow k.succ.succ.succ).mul q) :=
          Eq.subst (motive := fun s : Int => Eq ((two.mul s).add ((two.pow k.succ.succ).mul t))
            ((two.pow k.succ.succ.succ).mul q)) (signedSum_succ a e k.succ) hq
        have zero : intOrdered.ZeroAt vars (((Expr.two.mul lowest).add
            ((power.mul .two).mul e3)).sub (((power.mul .two).mul .two).mul e4)) :=
          Z.zeroAt_sub start
        have halved : intOrdered.ZeroAt vars ((lowest.add (power.mul e3)).sub
            ((power.mul .two).mul e4)) :=
          Z.zeroAt_cancel Z.posAt_two (Z.zeroAt_of zero Omega.rfl)
        let half := (((power.mul e4).sub (e5.mul e3)).sub e2).sub (e0.mul e1)
        have none : Eq (e Nat.zero) Int.zero := signed_even (signed Nat.zero)
          (Z.eqv_of_zeroAt (vars := vars) (a := e0) (b := Expr.two.mul half)
            (Z.zeroAt_of halved Omega.rfl))
        have gone : intOrdered.ZeroAt vars e0 := none
        have reduced : intOrdered.ZeroAt vars (((Expr.two.mul e2).add (power.mul e3)).sub
            ((power.mul .two).mul e4)) :=
          Z.zeroAt_of (Z.zeroAt_add halved (Z.zeroAt_mul gone
            ((Expr.two.mul e1).add .one).neg)) Omega.rfl
        (ih (shift a) (shift b) (shift e) t (fun i => signed i.succ) (Exists.intro q
          (Z.eqv_of_zeroAt (vars := vars) (a := (Expr.two.mul e2).add (power.mul e3))
            (b := (power.mul .two).mul e4) reduced))).elim fun r hr =>
          let next := Variables.cons (e Nat.zero) (.cons (b Nat.zero)
            (.cons (signedSum (shift b) (shift e) k.succ)
              (.cons t (.cons r (.cons (two.pow k) (.nil intRing))))))
          have gone : intOrdered.ZeroAt next e0 := none
          have result : intOrdered.ZeroAt next (((Expr.two.mul e2).add (power.mul e3)).sub
              ((power.mul .two).mul e4)) := Z.zeroAt_sub hr
          Exists.intro r (Eq.subst (motive := fun s : Int => Eq ((two.mul s).add
              ((two.pow k.succ.succ).mul t)) ((two.pow k.succ.succ.succ).mul r))
            (signedSum_succ b e k.succ).symm
            (Z.eqv_of_zeroAt (vars := next)
              (a := (Expr.two.mul lowest).add ((power.mul .two).mul e3))
              (b := ((power.mul .two).mul .two).mul e4)
              (Z.zeroAt_of (Z.zeroAt_add (Z.zeroAt_mul result .two) (Z.zeroAt_mul gone
                (Expr.two.mul ((Expr.two.mul e1).add .one)))) Omega.rfl)))) n ih) m

/-! ### The heap difference -/

private def collision (x y z : Bool) : Int :=
  Bool.rec (motive := fun _ => Int)
    (Bool.rec (motive := fun _ => Int) Int.zero (bit z.not).neg y)
    (Bool.rec (motive := fun _ => Int) (bit z) Int.zero y) x

private theorem collision_spec (x y z : Bool) :
    And (Signed (collision x y z))
      (Eq (((bit x).add (bit z)).sub ((bit y).add (bit (Bool.xor (Bool.xor x y) z))))
        (two.mul (collision x y z))) :=
  Bool.rec (motive := fun x => And (Signed (collision x y z))
      (Eq (((bit x).add (bit z)).sub ((bit y).add (bit (Bool.xor (Bool.xor x y) z))))
        (two.mul (collision x y z))))
    (Bool.rec (motive := fun y => And (Signed (collision .false y z))
        (Eq (((bit .false).add (bit z)).sub ((bit y).add (bit (Bool.xor (Bool.xor .false y) z))))
          (two.mul (collision .false y z))))
      (Bool.rec (motive := fun z => And (Signed (collision .false .false z))
          (Eq (((bit .false).add (bit z)).sub
            ((bit .false).add (bit (Bool.xor (Bool.xor .false .false) z))))
            (two.mul (collision .false .false z))))
        (And.intro (Or.inr (Or.inl rfl)) rfl) (And.intro (Or.inr (Or.inl rfl)) rfl) z)
      (Bool.rec (motive := fun z => And (Signed (collision .false .true z))
          (Eq (((bit .false).add (bit z)).sub
            ((bit .true).add (bit (Bool.xor (Bool.xor .false .true) z))))
            (two.mul (collision .false .true z))))
        (And.intro (Or.inl rfl) rfl) (And.intro (Or.inr (Or.inl rfl)) rfl) z) y)
    (Bool.rec (motive := fun y => And (Signed (collision .true y z))
        (Eq (((bit .true).add (bit z)).sub ((bit y).add (bit (Bool.xor (Bool.xor .true y) z))))
          (two.mul (collision .true y z))))
      (Bool.rec (motive := fun z => And (Signed (collision .true .false z))
          (Eq (((bit .true).add (bit z)).sub
            ((bit .false).add (bit (Bool.xor (Bool.xor .true .false) z))))
            (two.mul (collision .true .false z))))
        (And.intro (Or.inr (Or.inl rfl)) rfl) (And.intro (Or.inr (Or.inr rfl)) rfl) z)
      (Bool.rec (motive := fun z => And (Signed (collision .true .true z))
          (Eq (((bit .true).add (bit z)).sub
            ((bit .true).add (bit (Bool.xor (Bool.xor .true .true) z))))
            (two.mul (collision .true .true z))))
        (And.intro (Or.inr (Or.inl rfl)) rfl) (And.intro (Or.inr (Or.inl rfl)) rfl) z) y) x

private def digitSum (a : Nat → Int) (x : Nat → Bool) (m : Nat) : Int :=
  sumRange Int.zero Int.add (fun i => (bit (x i)).mul (weight a i)) m

private theorem digitSum_difference (a : Nat → Int) (x y z : Nat → Bool) (m : Nat) :
    Eq (((digitSum a x m).add (digitSum a z m)).sub ((digitSum a y m).add
        (digitSum a (fun i => Bool.xor (Bool.xor (x i) (y i)) (z i)) m)))
      (two.mul (signedSum a (fun i => collision (x i) (y i) (z i)) m)) :=
  let u := fun i => Bool.xor (Bool.xor (x i) (y i)) (z i)
  let s := signedSum a (fun i => collision (x i) (y i) (z i))
  Nat.rec (motive := fun m => Eq (((digitSum a x m).add (digitSum a z m)).sub
      ((digitSum a y m).add (digitSum a u m))) (two.mul (s m)))
    rfl
    (fun n ih =>
      let sums := Variables.cons (digitSum a x n) (.cons (digitSum a z n) (.cons (digitSum a y n)
        (.cons (digitSum a u n) (.cons (bit (x n)) (.cons (bit (z n)) (.cons (bit (y n))
          (.cons (bit (u n)) (fun i => Nat.rec (motive := fun _ => Int) (weight a n)
            (fun j _ => Nat.rec (motive := fun _ => Int) (s n)
              (fun _ _ => collision (x n) (y n) (z n)) j) i))))))))
      let e8 : Expr := .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
      let e9 : Expr := .var
        (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      let e10 : Expr := .var
        (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      have low : intOrdered.ZeroAt sums (((e0.add e1).sub (e2.add e3)).sub (Expr.two.mul e9)) :=
        Z.zeroAt_sub ih
      have digit : intOrdered.ZeroAt sums
          (((e4.add e5).sub (e6.add e7)).sub (Expr.two.mul e10)) :=
        Z.zeroAt_sub (collision_spec (x n) (y n) (z n)).right
      Z.eqv_of_zeroAt (vars := sums)
        (a := ((e0.add (e4.mul e8)).add (e1.add (e5.mul e8))).sub
          ((e2.add (e6.mul e8)).add (e3.add (e7.mul e8))))
        (b := Expr.two.mul (e9.add (e10.mul e8)))
        (Z.zeroAt_of (Z.zeroAt_add low (Z.zeroAt_mul digit e8)) Omega.rfl)) m

private theorem difference_eq (m : Nat) (a : Nat → Int) (c : Int) (f : (Nat → Bool) → Bool)
    (x y z : LiftWord) :
    Eq (heapDifference m a c f x y z)
      ((two.mul (signedSum a (fun i => collision (x.fst i) (y.fst i) (z.fst i)) m)).add
        ((two.pow m).mul
          (((bit (Bool.xor x.snd (f x.fst))).add (bit (Bool.xor z.snd (f z.fst)))).sub
          ((bit (Bool.xor y.snd (f y.fst))).add
            (bit (Bool.xor (liftHeap x y z).snd (f (liftHeap x y z).fst))))))) :=
  let w := liftHeap x y z
  let tail := Variables.cons (bit (Bool.xor y.snd (f y.fst))) (.cons
    (bit (Bool.xor w.snd (f w.fst))) (.cons (two.mul (signedSum a
      (fun i => collision (x.fst i) (y.fst i) (z.fst i)) m)) (.nil intRing)))
  let vars := Variables.cons (digitSum a x.fst m) (.cons (digitSum a z.fst m)
    (.cons (digitSum a y.fst m) (.cons (digitSum a w.fst m) (.cons c (.cons (two.pow m)
      (.cons (bit (Bool.xor x.snd (f x.fst))) (.cons (bit (Bool.xor z.snd (f z.fst))) tail)))))))
  let e8 : Expr := .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  let e9 : Expr := .var
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  let e10 : Expr := .var
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have low : intOrdered.ZeroAt vars (((e0.add e1).sub (e2.add e3)).sub e10) :=
    Z.zeroAt_sub (digitSum_difference a x.fst y.fst z.fst m)
  let value := fun s b : Expr => (e4.add s).add (e5.mul b)
  Z.eqv_of_zeroAt (vars := vars)
    (a := ((value e0 e6).add (value e1 e7)).sub ((value e2 e8).add (value e3 e9)))
    (b := e10.add (e5.mul ((e6.add e7).sub (e8.add e9)))) (Z.zeroAt_of low Omega.rfl)

private theorem agrees_of_agrees (m : Nat) (a b : Nat → Int) (c d : Int)
    (f : (Nat → Bool) → Bool) (x y z : LiftWord) (h : SwitchAgrees m a c f x y z) :
    SwitchAgrees m b d f x y z :=
  (divides_of_divides m a b (fun i => collision (x.fst i) (y.fst i) (z.fst i)) _
    (fun i => (collision_spec (x.fst i) (y.fst i) (z.fst i)).left)
    (h.elim fun k e => Exists.intro k ((difference_eq m a c f x y z).symm.trans e))).elim
    fun k e => Exists.intro k ((difference_eq m b d f x y z).trans e)

/-- For any integer multipliers `a`, any offset `c` and any Boolean switch `f` of the low word, the
switched value with weights `2^i (2 a i + 1)` respects the heap operation modulo `2^(m + 1)` at
exactly the triples where the switched value with weights `2^i` and no offset does. -/
theorem switch_agrees_iff (m : Nat) (a : Nat → Int) (c : Int) (f : (Nat → Bool) → Bool)
    (x y z : LiftWord) :
    Iff (SwitchAgrees m a c f x y z) (SwitchAgrees m (fun _ => Int.zero) Int.zero f x y z) :=
  Iff.intro (agrees_of_agrees m a (fun _ => Int.zero) c Int.zero f x y z)
    (agrees_of_agrees m (fun _ => Int.zero) a Int.zero c f x y z)

/-! ### Scores of samples -/

/-- The Boolean test whether the switched value respects the heap operation at a triple. -/
def switchTest (m : Nat) (a : Nat → Int) (c : Int) (f : (Nat → Bool) → Bool)
    (t : Prod LiftWord (Prod LiftWord LiftWord)) : Bool :=
  @Decidable.decide (SwitchAgrees m a c f t.fst t.snd.fst t.snd.snd)
    (Int.decidableDvd (two.pow m.succ) (heapDifference m a c f t.fst t.snd.fst t.snd.snd))

/-- The test returns true exactly at the triples that respect the heap operation. -/
theorem switchTest_iff (m : Nat) (a : Nat → Int) (c : Int) (f : (Nat → Bool) → Bool)
    (t : Prod LiftWord (Prod LiftWord LiftWord)) :
    Iff (Eq (switchTest m a c f t) Bool.true)
      (SwitchAgrees m a c f t.fst t.snd.fst t.snd.snd) :=
  Iff.intro (fun h => @of_decide_eq_true _ (Int.decidableDvd _ _) h)
    (fun h => @decide_eq_true _ (Int.decidableDvd _ _) h)

/-- The number of listed triples at which the switched value respects the heap operation. -/
def switchScore (m : Nat) (a : Nat → Int) (c : Int) (f : (Nat → Bool) → Bool)
    (sample : List (Prod LiftWord (Prod LiftWord LiftWord))) : Nat :=
  (sample.filter (switchTest m a c f)).length

private theorem test_eq {p q : Bool} (h : Iff (Eq p Bool.true) (Eq q Bool.true)) : Eq p q :=
  Bool.rec (motive := fun p => Iff (Eq p Bool.true) (Eq q Bool.true) → Eq p q)
    (fun h => Bool.rec (motive := fun q => Iff (Eq Bool.false Bool.true) (Eq q Bool.true) →
        Eq Bool.false q) (fun _ => rfl) (fun h => Bool.noConfusion (h.mpr rfl)) q h)
    (fun h => (h.mp rfl).symm) p h

/-- Every list of triples has the same score for the weights `2^i (2 a i + 1)` with an offset as for
the weights `2^i` without one, whatever the Boolean switch of the low word. -/
theorem switchScore_eq (m : Nat) (a : Nat → Int) (c : Int) (f : (Nat → Bool) → Bool)
    (sample : List (Prod LiftWord (Prod LiftWord LiftWord))) :
    Eq (switchScore m a c f sample) (switchScore m (fun _ => Int.zero) Int.zero f sample) :=
  let p := switchTest m a c f
  let q := switchTest m (fun _ => Int.zero) Int.zero f
  have same : ∀ t, Eq (p t) (q t) := fun t => test_eq
    ((switchTest_iff m a c f t).trans ((switch_agrees_iff m a c f t.fst t.snd.fst t.snd.snd).trans
      (switchTest_iff m (fun _ => Int.zero) Int.zero f t).symm))
  List.rec (motive := fun s => Eq (s.filter p).length (s.filter q).length) rfl
    (fun t tail ih => Bool.rec
      (motive := fun b => Eq (p t) b →
        Eq (List.filter p (List.cons t tail)).length (List.filter q (List.cons t tail)).length)
      (fun e =>
        have no : ∀ {b : Bool}, Eq b Bool.false → Not (Eq b Bool.true) :=
          fun g h => Bool.noConfusion (h.symm.trans g)
        (congrArg List.length (List.filter_cons_of_neg (no e))).trans (ih.trans
          (congrArg List.length (List.filter_cons_of_neg (no ((same t).symm.trans e)))).symm))
      (fun e =>
        (congrArg List.length (List.filter_cons_of_pos e)).trans ((congrArg Nat.succ ih).trans
          (congrArg List.length (List.filter_cons_of_pos ((same t).symm.trans e))).symm))
      (p t) rfl) sample

end Omega.WeightedDigits

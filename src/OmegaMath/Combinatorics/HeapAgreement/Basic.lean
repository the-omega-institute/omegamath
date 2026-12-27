/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.FixedWord

/-!
Omega original.

The number of ordered triples of words on which a labeling turns `x - y + z` modulo a power of
two into bitwise exclusive-or, and how that number changes when words gain a highest bit.
-/

noncomputable section

@[expose] public section

namespace Omega.HeapAgreement

open FixedWord

/-- The cyclic ternary operation `x - y + z` on words of width `m`, taken modulo `2 ^ m`. -/
def heap {m : Nat} (x y z : FixedWord m) : FixedWord m := add (sub x y) z

/-- The exclusive or of the labels of three words. -/
def labelXor {m : Nat} (q : FixedWord m → FixedWord m) (x y z : FixedWord m) : FixedWord m :=
  xor (xor (q x) (q y)) (q z)

/-- Whether the labeling `q` turns `x - y + z` into the exclusive or of the three labels. -/
def agrees {m : Nat} (q : FixedWord m → FixedWord m) (x y z : FixedWord m) : Bool :=
  same (q (heap x y z)) (labelXor q x y z)

/-- The sum of a function over all ordered triples of words of width `m`. -/
def tripleSum (m : Nat) (f : FixedWord m → FixedWord m → FixedWord m → Nat) : Nat :=
  sum m (fun x => sum m (fun y => sum m (fun z => f x y z)))

/-- The number of ordered triples `(x, y, z)` of words of width `m` with
`q (x - y + z) = q x xor q y xor q z`. -/
def agreementCount {m : Nat} (q : FixedWord m → FixedWord m) : Nat :=
  tripleSum m (fun x y z => bitValue (agrees q x y z))

/-- The labeling `Q` of longer words lifts `q`: dropping the highest bit commutes with
labeling. -/
def Compatible {m : Nat} (q : FixedWord m → FixedWord m)
    (Q : FixedWord m.succ → FixedWord m.succ) : Prop :=
  ∀ x, Eq (low (Q x)) (q (low x))

/-- The two words that differ only in the highest bit always get different labels. -/
def SeparatesFibers {m : Nat} (Q : FixedWord m.succ → FixedWord m.succ) : Prop :=
  ∀ x : FixedWord m, Not (Eq (Q (cons Bool.true x)) (Q (cons Bool.false x)))

/-- A triple is counted exactly when the labels satisfy the exclusive-or equation. -/
theorem agrees_iff {m : Nat} (q : FixedWord m → FixedWord m) (x y z : FixedWord m) :
    Iff (Eq (agrees q x y z) Bool.true)
      (Eq (q (heap x y z)) (xor (xor (q x) (q y)) (q z))) :=
  same_iff _ _

/-- On numbers, the ternary operation is `x - y + z` modulo `2 ^ m`. -/
theorem value_heap {m : Nat} (x y z : FixedWord m) :
    Eq (value (heap x y z)) (Nat.mod
      ((Nat.mod ((value x).add ((Nat.pow 2 m).sub (value y))) (Nat.pow 2 m)).add (value z))
      (Nat.pow 2 m)) :=
  (value_add (sub x y) z).trans
    (congrArg (fun n => Nat.mod (n.add (value z)) (Nat.pow 2 m)) (value_sub x y))

/-! ### Sums over triples -/

/-- The sum of a function over the eight triples of bits. -/
def bitTripleSum (f : Bool → Bool → Bool → Nat) : Nat :=
  let pair (a b : Bool) := (f a b Bool.false).add (f a b Bool.true)
  ((pair Bool.false Bool.false).add (pair Bool.false Bool.true)).add
    ((pair Bool.true Bool.false).add (pair Bool.true Bool.true))

/-- Sums over triples of bits of functions that agree everywhere are equal. -/
theorem bitTripleSum_congr {f g : Bool → Bool → Bool → Nat}
    (h : ∀ a b c, Eq (f a b c) (g a b c)) : Eq (bitTripleSum f) (bitTripleSum g) :=
  have join : ∀ {i j k l : Nat}, Eq i j → Eq k l → Eq (i.add k) (j.add l) :=
    fun h g => (congrArg (fun n => Nat.add n _) h).trans (congrArg (Nat.add _) g)
  have pair : ∀ a b, Eq ((f a b Bool.false).add (f a b Bool.true))
      ((g a b Bool.false).add (g a b Bool.true)) := fun a b =>
    join (h a b Bool.false) (h a b Bool.true)
  join (join (pair _ _) (pair _ _)) (join (pair _ _) (pair _ _))

/-- Sums over triples of functions that agree everywhere are equal. -/
theorem tripleSum_congr {m : Nat} {f g : FixedWord m → FixedWord m → FixedWord m → Nat}
    (h : ∀ x y z, Eq (f x y z) (g x y z)) : Eq (tripleSum m f) (tripleSum m g) :=
  sum_congr m (fun x => sum_congr m (fun y => sum_congr m (fun z => h x y z)))

/-- A sum over triples is monotone in its terms. -/
theorem tripleSum_le {m : Nat} {f g : FixedWord m → FixedWord m → FixedWord m → Nat}
    (h : ∀ x y z, Nat.le (f x y z) (g x y z)) : Nat.le (tripleSum m f) (tripleSum m g) :=
  sum_le_sum m (fun x => sum_le_sum m (fun y => sum_le_sum m (fun z => h x y z)))

/-- A constant factor can be taken out of a sum over triples. -/
theorem tripleSum_mul (m k : Nat) (f : FixedWord m → FixedWord m → FixedWord m → Nat) :
    Eq (tripleSum m (fun x y z => Nat.mul k (f x y z))) (Nat.mul k (tripleSum m f)) :=
  (sum_congr m (fun x => (sum_congr m (fun y => sum_mul m k (f x y))).trans
    (sum_mul m k (fun y => sum m (f x y))))).trans
    (sum_mul m k (fun x => sum m (fun y => sum m (f x y))))

/-- The sum over triples of a termwise sum is the sum of the two sums. -/
theorem tripleSum_add (m : Nat) (f g : FixedWord m → FixedWord m → FixedWord m → Nat) :
    Eq (tripleSum m (fun x y z => (f x y z).add (g x y z)))
      ((tripleSum m f).add (tripleSum m g)) :=
  (sum_congr m (fun x => (sum_congr m (fun y => sum_add m (f x y) (g x y))).trans
    (sum_add m (fun y => sum m (f x y)) (fun y => sum m (g x y))))).trans
    (sum_add m (fun x => sum m (fun y => sum m (f x y))) (fun x => sum m (fun y => sum m (g x y))))

/-- Summing over triples of longer words is summing over the lower words and, for each of them,
over the eight triples of highest bits. -/
theorem tripleSum_succ (m : Nat)
    (f : FixedWord m.succ → FixedWord m.succ → FixedWord m.succ → Nat) :
    Eq (tripleSum m.succ f) (tripleSum m (fun x y z =>
      bitTripleSum (fun a b c => f (cons a x) (cons b y) (cons c z)))) :=
  let g (a b c : Bool) (x y z : FixedWord m) := f (cons a x) (cons b y) (cons c z)
  let pair (a b : Bool) (x y z : FixedWord m) :=
    (g a b Bool.false x y z).add (g a b Bool.true x y z)
  let four (a : Bool) (x y z : FixedWord m) :=
    (pair a Bool.false x y z).add (pair a Bool.true x y z)
  have middle : ∀ (a : Bool) (x : FixedWord m),
      Eq (sum m (fun y => (sum m (pair a Bool.false x y)).add (sum m (pair a Bool.true x y))))
        (sum m (fun y => sum m (four a x y))) := fun a x =>
    sum_congr m (fun y =>
      (sum_add m (pair a Bool.false x y) (pair a Bool.true x y)).symm)
  sum_congr m (fun x =>
    ((congrArg (fun n => Nat.add n _) (middle Bool.false x)).trans
      (congrArg (Nat.add (sum m (fun y => sum m (four Bool.false x y))))
        (middle Bool.true x))).trans
      ((sum_add m (fun y => sum m (four Bool.false x y))
        (fun y => sum m (four Bool.true x y))).symm.trans
        (sum_congr m (fun y => (sum_add m (four Bool.false x y) (four Bool.true x y)).symm))))

/-! ### One more bit -/

/-- The bit passed into the next higher position by `x - y + z`: the borrow of `x - y` and the
carry of the following addition together. -/
def passed {m : Nat} (x y z : FixedWord m) : Bool :=
  bitXor (borrow x y) (carry (sub x y) z)

/-- The exclusive or of a bit-valued function over the four words `x`, `y`, `z` and
`x - y + z`. -/
def fourXor {m : Nat} (f : FixedWord m → Bool) (x y z : FixedWord m) : Bool :=
  bitXor (bitXor (bitXor (f x) (f y)) (f z)) (f (heap x y z))

/-- The highest label bit of the word whose own highest bit is zero. -/
def switch {m : Nat} (Q : FixedWord m.succ → FixedWord m.succ) (x : FixedWord m) : Bool :=
  top (Q (cons Bool.false x))

/-- Whether the lower words `x`, `y`, `z` agree under `q` and the bit passed upwards is the
one that the lift `Q` needs. -/
def liftAgrees {m : Nat} (q : FixedWord m → FixedWord m)
    (Q : FixedWord m.succ → FixedWord m.succ)
    (x y z : FixedWord m) : Bool :=
  Bool.and (agrees q x y z) (Bool.not (bitXor (passed x y z) (fourXor (switch Q) x y z)))

private theorem top_flip {m : Nat} {u v : FixedWord m.succ} (h : Eq (low u) (low v))
    (ne : Not (Eq u v)) : Eq (top u) (Bool.not (top v)) :=
  have key : ∀ a b : Bool, Not (Eq a b) → Eq a (Bool.not b) :=
    Bool.rec (motive := fun a => ∀ b, Not (Eq a b) → Eq a (Bool.not b))
      (Bool.rec (fun h => (h rfl).elim) (fun _ => rfl))
      (Bool.rec (fun _ => rfl) (fun h => (h rfl).elim))
  key _ _ (fun e => ne ((congrArg (fun a => cons a (low u)) e).trans (congrArg (cons (top v)) h)))

/-- A compatible lift that separates fibers keeps the lower label and adds to the highest bit a
bit that depends only on the lower word. -/
theorem lift_cons {m : Nat} {q : FixedWord m → FixedWord m}
    {Q : FixedWord m.succ → FixedWord m.succ} (h : Compatible q Q) (sep : SeparatesFibers Q)
    (a : Bool) (x : FixedWord m) :
    Eq (Q (cons a x)) (cons (bitXor a (switch Q x)) (q x)) :=
  have highest : Eq (top (Q (cons a x))) (bitXor a (switch Q x)) :=
    Bool.rec (motive := fun a => Eq (top (Q (cons a x))) (bitXor a (switch Q x))) rfl
      (top_flip ((h (cons Bool.true x)).trans (h (cons Bool.false x)).symm) (sep x)) a
  (congrArg (fun b => cons b (low (Q (cons a x)))) highest).trans
    (congrArg (cons (bitXor a (switch Q x))) (h (cons a x)))

private theorem bits_cancel (w : FixedWord 9) :
    let a := top w
    let w1 := low w
    let b := top w1
    let w2 := low w1
    let c := top w2
    let w3 := low w2
    let p := top w3
    let r := top (low w3)
    let w5 := low (low w3)
    let f := top w5
    let g := top (low w5)
    let h := top (low (low w5))
    let j := top (low (low (low w5)))
    Eq (Bool.not (bitXor (bitXor (bitXor (bitXor (bitXor (bitXor a b) p) c) r) j)
        (bitXor (bitXor (bitXor a f) (bitXor b g)) (bitXor c h))))
      (Bool.not (bitXor (bitXor p r) (bitXor (bitXor (bitXor f g) h) j))) :=
  eq_of_not_xor (all_apply 9 (p := fun w =>
    let a := top w
    let w1 := low w
    let b := top w1
    let w2 := low w1
    let c := top w2
    let w3 := low w2
    let p := top w3
    let r := top (low w3)
    let w5 := low (low w3)
    let f := top w5
    let g := top (low w5)
    let h := top (low (low w5))
    let j := top (low (low (low w5)))
    Bool.not (bitXor (Bool.not (bitXor (bitXor (bitXor (bitXor (bitXor (bitXor a b) p) c) r) j)
        (bitXor (bitXor (bitXor a f) (bitXor b g)) (bitXor c h))))
      (Bool.not (bitXor (bitXor p r) (bitXor (bitXor (bitXor f g) h) j))))) rfl w)

/-- Whether three longer words agree under a compatible separating lift does not depend on
their highest bits. -/
theorem agrees_cons {m : Nat} {q : FixedWord m → FixedWord m}
    {Q : FixedWord m.succ → FixedWord m.succ} (h : Compatible q Q) (sep : SeparatesFibers Q)
    (a b c : Bool) (x y z : FixedWord m) :
    Eq (agrees Q (cons a x) (cons b y) (cons c z)) (liftAgrees q Q x y z) :=
  let v := heap x y z
  let s := bitXor (bitXor (bitXor (bitXor a b) (borrow x y)) c) (carry (sub x y) z)
  have left : Eq (Q (heap (cons a x) (cons b y) (cons c z)))
      (cons (bitXor s (switch Q v)) (q v)) := lift_cons h sep s v
  have right : Eq (labelXor Q (cons a x) (cons b y) (cons c z))
      (FixedWord.xor (FixedWord.xor (cons (bitXor a (switch Q x)) (q x))
        (cons (bitXor b (switch Q y)) (q y)))
        (cons (bitXor c (switch Q z)) (q z))) :=
    (congrArg (fun u => FixedWord.xor (FixedWord.xor u _) _) (lift_cons h sep a x)).trans
      ((congrArg (fun u => FixedWord.xor (FixedWord.xor _ u) _) (lift_cons h sep b y)).trans
        (congrArg (FixedWord.xor _) (lift_cons h sep c z)))
  (congrArg (fun u => same u _) left).trans ((congrArg (same _) right).trans
    (congrArg (Bool.and (agrees q x y z)) (bits_cancel
      (cons a (cons b (cons c (cons (borrow x y) (cons (carry (sub x y) z)
        (cons (switch Q x) (cons (switch Q y) (cons (switch Q z) (cons (switch Q v)
          empty))))))))))))

private theorem eight_times (b : Bool) :
    Eq (bitTripleSum (fun _ _ _ => bitValue b)) (Nat.mul 8 (bitValue b)) :=
  Bool.rec (motive := fun b =>
    Eq (bitTripleSum (fun _ _ _ => bitValue b)) (Nat.mul 8 (bitValue b))) rfl rfl b

/-- Under a compatible separating lift every agreeing lower triple that passes the right bit
contributes all eight choices of highest bits, and no other triple contributes. -/
theorem agreementCount_lift {m : Nat} {q : FixedWord m → FixedWord m}
    {Q : FixedWord m.succ → FixedWord m.succ} (h : Compatible q Q) (sep : SeparatesFibers Q) :
    Eq (agreementCount Q)
      (tripleSum m (fun x y z => Nat.mul 8 (bitValue (liftAgrees q Q x y z)))) :=
  (tripleSum_succ m _).trans (tripleSum_congr (fun x y z =>
    (bitTripleSum_congr (fun a b c => congrArg bitValue (agrees_cons h sep a b c x y z))).trans
      (eight_times (liftAgrees q Q x y z))))

/-! ### Two more bits -/

/-- The number `n` when the bit is one and zero otherwise. -/
def countIf (a : Bool) (n : Nat) : Nat := Bool.rec (motive := fun _ => Nat) Nat.zero n a

/-- The contribution of a lower triple to the count two bits higher: `p` and `r` are its borrow
and carry, and `f`, `g`, `h`, `j` give the highest label bits of `x`, `y`, `z` and
`x - y + z` for either value of the middle bit. -/
def block (p r : Bool) (f g h j : Bool → Bool) : Nat :=
  bitTripleSum (fun a b c => Nat.mul 8 (bitValue (Bool.not (bitXor
    (bitXor (borrowBit a b p) (carryBit (bitXor (bitXor a b) p) c r))
    (bitXor (bitXor (bitXor (f a) (g b)) (h c))
      (j (bitXor (bitXor (bitXor (bitXor a b) p) c) r)))))))

/-- A bit-valued function read from its two values. -/
def table (u v : Bool) (a : Bool) : Bool := Bool.rec (motive := fun _ => Bool) u v a

/-- Every bit-valued function of a bit is read from its two values. -/
theorem table_eq (f : Bool → Bool) (a : Bool) :
    Eq (f a) (table (f Bool.false) (f Bool.true) a) :=
  Bool.rec (motive := fun a => Eq (f a) (table (f Bool.false) (f Bool.true) a)) rfl rfl a

/-- A block depends only on the values of the four functions. -/
theorem block_table (p r : Bool) (f g h j : Bool → Bool) :
    Eq (block p r f g h j)
      (block p r (table (f Bool.false) (f Bool.true)) (table (g Bool.false) (g Bool.true))
        (table (h Bool.false) (h Bool.true)) (table (j Bool.false) (j Bool.true))) :=
  bitTripleSum_congr (fun a b c =>
    congrArg (fun w => Nat.mul 8 (bitValue (Bool.not (bitXor
        (bitXor (borrowBit a b p) (carryBit (bitXor (bitXor a b) p) c r)) w))))
      ((congrArg (fun u => bitXor (bitXor (bitXor u (g b)) (h c)) _) (table_eq f a)).trans
        ((congrArg (fun u => bitXor (bitXor (bitXor _ u) (h c)) _) (table_eq g b)).trans
          ((congrArg (fun u => bitXor (bitXor _ u) _) (table_eq h c)).trans
            (congrArg (bitXor _) (table_eq j _))))))

private theorem gather (k : Bool) (f : Bool → Bool → Bool → Bool) :
    Eq (bitTripleSum (fun a b c => Nat.mul 8 (bitValue (Bool.and k (f a b c)))))
      (countIf k (bitTripleSum (fun a b c => Nat.mul 8 (bitValue (f a b c))))) :=
  Bool.rec (motive := fun k =>
    Eq (bitTripleSum (fun a b c => Nat.mul 8 (bitValue (Bool.and k (f a b c)))))
      (countIf k (bitTripleSum (fun a b c => Nat.mul 8 (bitValue (f a b c)))))) rfl rfl k

/-- The highest label bit after two lifts, for either value of the middle bit. -/
def middleSwitch {m : Nat} (R : FixedWord m.succ.succ → FixedWord m.succ.succ)
    (x : FixedWord m) (a : Bool) : Bool := switch R (cons a x)

/-- The block of a lower triple under the labeling `R` two bits higher. -/
def blockOf {m : Nat} (R : FixedWord m.succ.succ → FixedWord m.succ.succ)
    (x y z : FixedWord m) : Nat :=
  block (borrow x y) (carry (sub x y) z) (middleSwitch R x) (middleSwitch R y)
    (middleSwitch R z) (middleSwitch R (heap x y z))

/-- After two compatible separating lifts the count is the sum of the blocks of the lower
triples that agree in the middle layer. -/
theorem agreementCount_two_lifts {m : Nat} {q : FixedWord m → FixedWord m}
    {Q : FixedWord m.succ → FixedWord m.succ}
    {R : FixedWord m.succ.succ → FixedWord m.succ.succ}
    (h : Compatible q Q) (sepQ : SeparatesFibers Q) (h' : Compatible Q R)
    (sepR : SeparatesFibers R) :
    Eq (agreementCount R)
      (tripleSum m (fun x y z => countIf (liftAgrees q Q x y z) (blockOf R x y z))) :=
  (agreementCount_lift h' sepR).trans ((tripleSum_succ m _).trans (tripleSum_congr (fun x y z =>
    (bitTripleSum_congr (fun a b c =>
      congrArg (fun k => Nat.mul 8 (bitValue (Bool.and k _)))
        (agrees_cons h sepQ a b c x y z))).trans (gather (liftAgrees q Q x y z) _))))

end Omega.HeapAgreement

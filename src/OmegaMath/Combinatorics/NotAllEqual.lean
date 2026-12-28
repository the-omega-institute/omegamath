/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Bool
public import OmegaMath.Algebra.Ring.AxisAffine.WordCount

/-!
Omega original.

A nonconstant binary triple has a unique minority position and a majority bit.
An operation preserving such triples is determined by one coordinate. To find it,
follow the operation along the sequence of tuples with an increasing prefix of ones.
-/

noncomputable section

@[expose] public section

namespace Omega.NotAllEqual

open ClosedWord FiniteCount

/-- A triple of bits. -/
abbrev Triple := Prod F2 (Prod F2 F2)

/-- Exchange the two bits. -/
def flipBit (a : F2) : F2 := a.add .one

/-- The not-all-equal test returns one on nonconstant triples. -/
def nae (x : Triple) : F2 :=
  Bool.rec .one (Bool.rec .one .zero (F2.beq x.fst x.snd.snd)) (F2.beq x.fst x.snd.fst)

/-- The natural-number indicator of a nonconstant triple. -/
def weight (x : Triple) : Nat := F2.rec (motive := fun _ => Nat) 0 1 (nae x)

/-- Flip every bit of a triple. -/
def flip (x : Triple) : Triple := ⟨flipBit x.fst, flipBit x.snd.fst, flipBit x.snd.snd⟩

/-- Spin reversal preserves the not-all-equal test. -/
theorem spinFlip (a b c : F2) : Eq (nae (flip ⟨a, b, c⟩)) (nae ⟨a, b, c⟩) :=
  F2.rec (motive := fun a => ∀ b c, Eq (nae (flip ⟨a, b, c⟩)) (nae ⟨a, b, c⟩))
    (F2.rec (F2.rec rfl rfl) (F2.rec rfl rfl))
    (F2.rec (F2.rec rfl rfl) (F2.rec rfl rfl)) a b c

/-- Place the minority bit at position `i`, with majority bit `b`. -/
def minority (i : Axis) (b : F2) : Triple :=
  Axis.rec (motive := fun _ => Triple) ⟨flipBit b, b, b⟩ ⟨b, flipBit b, b⟩ ⟨b, b, flipBit b⟩ i

/-- Read the minority position and majority bit of a nonconstant triple. -/
def selector (x : Triple) : Prod Axis F2 :=
  Bool.rec (motive := fun _ => Prod Axis F2)
    (Bool.rec ⟨.first, x.snd.fst⟩ ⟨.second, x.fst⟩ (F2.beq x.fst x.snd.snd))
    ⟨.third, x.fst⟩ (F2.beq x.fst x.snd.fst)

/-- Every position and bit give a satisfying triple which decodes to that pair. -/
theorem decodeMinority (i : Axis) (b : F2) :
    And (Eq (nae (minority i b)) .one) (Eq (selector (minority i b)) ⟨i, b⟩) :=
  Axis.rec (motive := fun i => ∀ b,
      And (Eq (nae (minority i b)) .one) (Eq (selector (minority i b)) ⟨i, b⟩))
    (F2.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) (F2.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
    (F2.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) i b

/-- Every satisfying triple is recovered from its minority position and majority bit. -/
theorem encodeMinority (a b c : F2) (h : Eq (nae ⟨a, b, c⟩) .one) :
    Eq (minority (selector ⟨a, b, c⟩).fst (selector ⟨a, b, c⟩).snd) ⟨a, b, c⟩ :=
  have no {P : Prop} (e : Eq F2.zero .one) : P := False.elim (F2.zero_ne_one e)
  F2.rec (motive := fun a => ∀ b c, Eq (nae ⟨a, b, c⟩) .one →
      Eq (minority (selector ⟨a, b, c⟩).fst (selector ⟨a, b, c⟩).snd) ⟨a, b, c⟩)
    (F2.rec (F2.rec no (fun _ => rfl)) (F2.rec (fun _ => rfl) (fun _ => rfl)))
    (F2.rec (F2.rec (fun _ => rfl) (fun _ => rfl)) (F2.rec (fun _ => rfl) no)) a b c h

/-- Three possible minority positions and two possible majority bits give six triples. -/
theorem naeCount : HasCount Eq (fun t => Eq (nae t) .one) 6 :=
  have bits : HasCard (Eq (α := F2)) 2 :=
    HasCount.image eqEquivalence hasCard_bool F2.ofBool (fun _ _ => True.intro)
      (fun _ _ _ _ => congrArg F2.ofBool)
      (fun a b _ _ e => (F2.toBool_ofBool a).symm.trans
        ((congrArg F2.toBool e).trans (F2.toBool_ofBool b)))
      (fun a _ => ⟨a.toBool, True.intro, (F2.ofBool_toBool a).symm⟩)
  HasCount.image eqEquivalence (HasCard.prod eqEquivalence eqEquivalence
      (Axis.hasNumbering.hasCard eqEquivalence) bits)
    (fun p => minority p.fst p.snd) (fun p _ => (decodeMinority p.fst p.snd).left)
    (fun _ _ _ _ e => Eq.map₂ minority e.left e.right)
    (fun p q _ _ e =>
      have pair := (decodeMinority p.fst p.snd).right.symm.trans
        ((congrArg selector e).trans (decodeMinority q.fst q.snd).right)
      ⟨congrArg Prod.fst pair, congrArg Prod.snd pair⟩)
    (fun t h => ⟨selector t, True.intro, (encodeMinority t.fst t.snd.fst t.snd.snd h).symm⟩)

private theorem move {a b c x y z : F2} (ha : Eq a x) (hb : Eq b y) (hc : Eq c z) :
    Eq (nae ⟨a, b, c⟩) (nae ⟨x, y, z⟩) :=
  congrArg nae (Eq.map₂ Prod.mk ha (Eq.map₂ Prod.mk hb hc))

private theorem mono (a : F2) : Not (Eq (nae ⟨a, a, a⟩) .one) :=
  F2.rec (motive := fun a => Not (Eq (nae ⟨a, a, a⟩) .one)) F2.zero_ne_one F2.zero_ne_one a

private theorem force (a b : F2) (h : Eq (nae ⟨a, a, b⟩) .one) : Eq b (flipBit a) :=
  F2.rec (motive := fun a => ∀ b, Eq (nae ⟨a, a, b⟩) .one → Eq b (flipBit a))
    (F2.rec (fun e => False.elim (F2.zero_ne_one e)) (fun _ => rfl))
    (F2.rec (fun _ => rfl) (fun e => False.elim (F2.zero_ne_one e))) a b h

variable {k : Nat}

/-- A polymorphism sends three tuples satisfying NAE at each coordinate to an NAE triple. -/
def Preserves (f : (Fin k → F2) → F2) : Prop :=
  ∀ x y z, (∀ i, Eq (nae ⟨x i, y i, z i⟩) .one) → Eq (nae ⟨f x, f y, f z⟩) .one

/-- Flip a tuple pointwise. -/
def dual (x : Fin k → F2) (i : Fin k) : F2 := flipBit (x i)

/-- Every preserving operation commutes with flipping all bits. -/
theorem selfDual {f : (Fin k → F2) → F2} (h : Preserves f) (x : Fin k → F2) :
    Eq (f (dual x)) (flipBit (f x)) :=
  force _ _ (h x x (dual x) (fun i => (decodeMinority .third (x i)).left))

private def initial (m : Nat) (i : Fin k) : F2 := F2.ofBool (Nat.ble i.val.succ m)

private theorem below {m : Nat} (i : Fin k) (h : Nat.lt i.val m) : Eq (initial m i) .one :=
  congrArg F2.ofBool (Nat.ble_eq_true_of_le h)

private theorem above {m : Nat} (i : Fin k) (h : Nat.le m i.val) : Eq (initial m i) .zero :=
  (Bool.eq_false_or_eq_true (Nat.ble i.val.succ m)).elim
    (fun e => False.elim (Nat.not_lt_of_ge h (Nat.le_of_ble_eq_true e)))
    (fun e => congrArg F2.ofBool e)

private theorem changeIndex (g : Nat → F2) (n : Nat) (h : Not (Eq (g 0) (g n))) :
    Exists fun j => And (Nat.lt j n) (Eq (flipBit (g j.succ)) (g j)) :=
  Nat.rec (motive := fun n => Not (Eq (g 0) (g n)) →
      Exists fun j => And (Nat.lt j n) (Eq (flipBit (g j.succ)) (g j)))
    (fun e => False.elim (e rfl)) (fun m ih e =>
      have split (a b : F2) : Or (Eq a b) (Eq (flipBit b) a) :=
        F2.rec (motive := fun a => ∀ b, Or (Eq a b) (Eq (flipBit b) a))
          (F2.rec (.inl rfl) (.inr rfl)) (F2.rec (.inr rfl) (.inl rfl)) a b
      (split (g m) (g m.succ)).elim
        (fun s => (ih (fun d => e (d.trans s))).elim fun j q =>
          ⟨j, Nat.lt_succ_of_lt q.left, q.right⟩)
        (fun s => ⟨m, Nat.lt_succ_self m, s⟩)) n h

private theorem pivot (i : Fin k) (x : Fin k → F2) (hx : Eq (x i) .one) (t : Fin k) :
    Eq (nae ⟨initial i.val t, dual (initial i.val.succ) t, x t⟩) .one :=
  match Nat.lt_trichotomy t.val i.val with
  | .inl l => (move (below t l) (congrArg flipBit (below t (Nat.lt_succ_of_lt l)))
      (Eq.refl (x t))).trans (F2.rec (motive := fun b => Eq (nae ⟨.one, .zero, b⟩) .one)
        rfl rfl (x t))
  | .inr (.inl e) =>
    (move (above t (Nat.le_of_eq e.symm)) (congrArg flipBit (below t (Nat.lt_succ_of_le
      (Nat.le_of_eq e)))) ((congrArg x (Fin.eq_of_val_eq e)).trans hx))
  | .inr (.inr r) => (move (above t (Nat.le_of_lt r)) (congrArg flipBit (above t r))
      (Eq.refl (x t))).trans (F2.rec (motive := fun b => Eq (nae ⟨.zero, .one, b⟩) .one)
        rfl rfl (x t))

/-- Every finite-arity NAE polymorphism is a projection or a flipped projection. -/
theorem allArity {f : (Fin k → F2) → F2} (h : Preserves f) :
    Exists fun i : Fin k => Or (∀ x, Eq (f x) (x i)) (∀ x, Eq (f x) (flipBit (x i))) :=
  let g := fun m => f (initial m)
  have diff : Not (Eq (g 0) (g k)) := fun e => mono (g 0)
    ((move rfl rfl e).trans (h (initial 0) (initial 0) (initial k) (fun i =>
      move (above i (Nat.zero_le _)) (above i (Nat.zero_le _)) (below i i.isLt))))
  let ⟨j, lt, same⟩ := changeIndex g k diff
  let i : Fin k := ⟨j, lt⟩
  have win (x : Fin k → F2) (hx : Eq (x i) .one) : Eq (f x) (flipBit (g j)) :=
    force _ _ ((move rfl ((selfDual h (initial j.succ)).trans same).symm rfl).trans
      (h (initial j) (dual (initial j.succ)) x (pivot i x hx)))
  have inv (a : F2) : Eq (flipBit (flipBit a)) a := F2.rec rfl rfl a
  have lose (x : Fin k → F2) (hx : Eq (x i) .zero) : Eq (f x) (g j) :=
    (inv _).symm.trans ((congrArg flipBit ((selfDual h x).symm.trans
      (win (dual x) (congrArg flipBit hx)))).trans (inv _))
  have split (a : F2) : Or (Eq a .zero) (Eq a .one) :=
    F2.rec (motive := fun a => Or (Eq a .zero) (Eq a .one)) (.inl rfl) (.inr rfl) a
  ⟨i, (split (g j)).elim
    (fun e => .inl fun x => (split (x i)).elim
      (fun t => (lose x t).trans (e.trans t.symm))
      (fun t => (win x t).trans ((congrArg flipBit e).trans t.symm)))
    (fun e => .inr fun x => (split (x i)).elim
      (fun t => (lose x t).trans (e.trans (congrArg flipBit t).symm))
      (fun t => (win x t).trans (congrArg flipBit (e.trans t.symm))))⟩

/-- **The NAE polymorphisms in every arity are exactly the signed projections.** -/
theorem preserves_iff (f : (Fin k → F2) → F2) :
    Iff (Preserves f) (Exists fun i : Fin k =>
      Or (∀ x, Eq (f x) (x i)) (∀ x, Eq (f x) (flipBit (x i)))) :=
  ⟨allArity, fun p x y z h => p.elim fun i s => s.elim
    (fun e => (move (e x) (e y) (e z)).trans (h i))
    (fun e => (move (e x) (e y) (e z)).trans ((spinFlip (x i) (y i) (z i)).trans (h i)))⟩

/-- The two signed projections preserve NAE in every arity. -/
theorem converse {i : Fin k} :
    And (Preserves (fun x => x i)) (Preserves (fun x => flipBit (x i))) :=
  ⟨fun _ _ _ h => h i,
    fun x y z h => (spinFlip (x i) (y i) (z i)).trans (h i)⟩

/-- A ternary operation preserves NAE coordinatewise. -/
def TernaryPreserves (f : F2 → F2 → F2 → F2) : Prop :=
  ∀ x y z : Triple, Eq (nae x) .one → Eq (nae y) .one → Eq (nae z) .one →
    Eq (nae ⟨f x.fst y.fst z.fst, f x.snd.fst y.snd.fst z.snd.fst,
      f x.snd.snd y.snd.snd z.snd.snd⟩) .one

/-- The three majority identities contradict preservation on the three unit triples. -/
theorem noMajority (f) (h : TernaryPreserves f) (a : ∀ x y, Eq (f x x y) x)
    (b : ∀ x y, Eq (f x y x) x) (c : ∀ x y, Eq (f y x x) x) : False :=
  F2.zero_ne_one ((move (c .zero .one) (b .zero .one) (a .zero .one)).symm.trans
    (h ⟨.one, .zero, .zero⟩ ⟨.zero, .one, .zero⟩ ⟨.zero, .zero, .one⟩ rfl rfl rfl))

/-- Neither Mal'tsev identity can be combined with the other in a preserving operation. -/
theorem noMaltsev (f) (h : TernaryPreserves f) (a : ∀ x y, Eq (f x x y) y)
    (b : ∀ x y, Eq (f x y y) x) : False :=
  F2.zero_ne_one ((move (b .zero .one) (a .one .zero) (a .zero .zero)).symm.trans
    (h ⟨.zero, .one, .zero⟩ ⟨.one, .one, .zero⟩ ⟨.one, .zero, .zero⟩ rfl rfl rfl))

/-- Commutativity alone rules out every binary polymorphism, including semilattices. -/
theorem noSemilattice (f : F2 → F2 → F2)
    (h : ∀ x y : Triple, Eq (nae x) .one → Eq (nae y) .one →
      Eq (nae ⟨f x.fst y.fst, f x.snd.fst y.snd.fst, f x.snd.snd y.snd.snd⟩) .one)
    (c : ∀ x y, Eq (f x y) (f y x)) : False :=
  mono (f .zero .one) ((move rfl (c .zero .one) rfl).trans
    (h ⟨.zero, .one, .zero⟩ ⟨.one, .zero, .one⟩ rfl rfl))

end Omega.NotAllEqual

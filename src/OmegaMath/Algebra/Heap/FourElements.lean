/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Bool
public import OmegaMath.Algebra.Heap.Discrepancy
public import OmegaMath.Data.Finite.Numbering

/-!
Omega original.

The cyclic group and the Klein group with four elements, both on pairs of bits. The identity map
between them attains both lower bounds for the number of triples on which `x · y⁻¹ · z` is not
preserved.
-/

noncomputable section

@[expose] public section

namespace Omega.HeapDiscrepancy

open FiniteCount

/-- A pair of a high bit and a low bit. -/
abbrev TwoBits : Type := Prod Bool Bool

/-- The cyclic group with four elements: addition of two-bit numbers with the carry of the low
bits, modulo four. -/
def cyclicFour : GroupOps TwoBits (Eq (α := TwoBits)) :=
  ⟨fun _ => ⟨.false, .false⟩,
    fun a b => ⟨Bool.xor (Bool.xor a.fst b.fst) (Bool.and a.snd b.snd), Bool.xor a.snd b.snd⟩,
    fun a => ⟨Bool.xor a.fst a.snd, a.snd⟩⟩

/-- The Klein group with four elements: addition of the bits without carry. -/
def kleinFour : GroupOps TwoBits (Eq (α := TwoBits)) :=
  ⟨fun _ => ⟨.false, .false⟩, fun a b => ⟨Bool.xor a.fst b.fst, Bool.xor a.snd b.snd⟩, fun a => a⟩

/-! ### Tests -/

private def sameBit (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) (Bool.not b) b a

private def same (a b : TwoBits) : Bool := Bool.and (sameBit a.fst b.fst) (sameBit a.snd b.snd)

private theorem absurd {p : Prop} (e : Eq Bool.false Bool.true) : p :=
  False.elim (Bool.ne_false_of_eq_true e rfl)

private theorem both {a b : Bool} : Eq (Bool.and a b) .true → And (Eq a .true) (Eq b .true) :=
  Bool.rec (motive := fun a => Eq (Bool.and a b) .true → And (Eq a .true) (Eq b .true))
    (fun h => absurd h) (fun h => ⟨rfl, h⟩) a

private theorem join {a b : Bool} (ha : Eq a .true) (hb : Eq b .true) :
    Eq (Bool.and a b) .true :=
  (congrArg (fun t => Bool.and t b) ha).trans hb

private theorem sameBit_iff (a b : Bool) : Iff (Eq (sameBit a b) .true) (Eq a b) :=
  Bool.rec (motive := fun a => ∀ b, Iff (Eq (sameBit a b) .true) (Eq a b))
    (Bool.rec ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun h => absurd h, fun h => absurd h⟩)
    (Bool.rec ⟨fun h => absurd h, fun h => absurd h.symm⟩ ⟨fun _ => rfl, fun _ => rfl⟩) a b

private theorem same_iff (a b : TwoBits) : Iff (Eq (same a b) .true) (Eq a b) :=
  ⟨fun h => (congrArg (fun t => Prod.mk t a.snd) ((sameBit_iff _ _).mp (both h).left)).trans
      (congrArg (Prod.mk b.fst) ((sameBit_iff _ _).mp (both h).right)),
    fun h => Eq.subst (motive := fun t => Eq (same a t) .true) h
      (join ((sameBit_iff a.fst a.fst).mpr rfl) ((sameBit_iff a.snd a.snd).mpr rfl))⟩

private theorem not_same_iff (a b : TwoBits) : Iff (Eq (Bool.not (same a b)) .true)
    (Not (Eq a b)) :=
  have flip (t : Bool) : Iff (Eq (Bool.not t) .true) (Not (Eq t .true)) :=
    Bool.rec (motive := fun t => Iff (Eq (Bool.not t) .true) (Not (Eq t .true)))
      ⟨fun _ e => absurd e, fun _ => rfl⟩ ⟨fun e => absurd e, fun no => False.elim (no rfl)⟩ t
  Iff.trans (flip _) (not_congr (same_iff a b))

private def every (p : TwoBits → Bool) : Bool :=
  Bool.and (Bool.and (p ⟨.false, .false⟩) (p ⟨.false, .true⟩))
    (Bool.and (p ⟨.true, .false⟩) (p ⟨.true, .true⟩))

private theorem of_every {p : TwoBits → Bool} (h : Eq (every p) .true) (a : TwoBits) :
    Eq (p a) .true :=
  Bool.rec (motive := fun x => ∀ y, Eq (p ⟨x, y⟩) .true)
    (Bool.rec (both (both h).left).left (both (both h).left).right)
    (Bool.rec (both (both h).right).left (both (both h).right).right) a.fst a.snd

private theorem laws {G : GroupOps TwoBits (Eq (α := TwoBits))}
    (assoc : Eq (every fun a => every fun b => every fun c =>
      same (G.mul (G.mul a b) c) (G.mul a (G.mul b c))) .true)
    (unit : Eq (every fun a => same (G.mul G.one a) a) .true)
    (inverse : Eq (every fun a => same (G.mul (G.inv a) a) G.one) .true) : G.Laws :=
  ⟨⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h g => Eq.trans h g⟩,
    fun _ _ _ _ h g => congr (congrArg G.mul h) g,
    fun a b c => (same_iff _ _).mp (of_every (p := fun c =>
        same (G.mul (G.mul a b) c) (G.mul a (G.mul b c))) (of_every (p := fun b => every fun c =>
        same (G.mul (G.mul a b) c) (G.mul a (G.mul b c))) (of_every assoc a) b) c),
    fun a => (same_iff _ _).mp (of_every (p := fun a => same (G.mul G.one a) a) unit a),
    fun a => (same_iff _ _).mp
      (of_every (p := fun a => same (G.mul (G.inv a) a) G.one) inverse a)⟩

/-- The cyclic group with four elements satisfies the group laws. -/
theorem cyclicFour_laws : cyclicFour.Laws := laws rfl rfl rfl

/-- The Klein group with four elements satisfies the group laws. -/
theorem kleinFour_laws : kleinFour.Laws := laws rfl rfl rfl

/-! ### Counts -/

private theorem hasSum_bool (c : Bool → Nat) :
    HasSum (Eq (α := Bool)) (fun _ => True) c (Nat.add (c .false) (c .true)) :=
  ⟨.cons .false (.cons .true .nil), ⟨fun _ _ => True.intro,
    ⟨fun _ m e => match List.eq_or_mem_of_mem_cons m with
        | .inl s => absurd (e.trans s)
        | .inr m => List.not_mem_nil m,
      fun _ m => False.elim (List.not_mem_nil m), True.intro⟩,
    fun b _ => Bool.rec ⟨.false, .head _, rfl⟩ ⟨.true, .tail _ (.head _), rfl⟩ b⟩, rfl⟩

private theorem count_bool (T : Bool → Bool) : HasCount (Eq (α := Bool))
    (fun b => Eq (T b) .true) (Nat.add (indicator T .false) (indicator T .true)) :=
  HasCount.congr (HasSum.count_test eqEquivalence (fun _ _ _ h => h) (fun _ _ e => congrArg T e)
    (hasSum_bool (indicator T))) (fun _ => ⟨fun h => h.right, fun h => ⟨True.intro, h⟩⟩)

/-- Counting over a first bit and then over the rest. -/
private theorem count_bit {B : Type} {F : B → B → Prop} (hF : Equivalence F)
    (T : Bool → B → Prop) (c : Bool → Nat) (rest : ∀ b, HasCount F (T b) (c b)) :
    HasCount (Both Eq F) (fun p => T p.fst p.snd) (Nat.add (c .false) (c .true)) :=
  HasCount.congr (HasSum.count_pairs eqEquivalence hF (Q := T) (hasSum_bool c)
      (fun _ _ _ h => h) (fun _ _ x e h => Eq.subst (motive := fun b => T b x) e h)
      (fun b _ => rest b))
    (fun _ => ⟨fun h => h.right, fun h => ⟨True.intro, h⟩⟩)

private theorem bits_eq {n : Nat} {P : TwoBits → Prop} (h : HasCount (Both Eq Eq) P n) :
    HasCount (Eq (α := TwoBits)) P n :=
  HasCount.image eqEquivalence h (fun p => p) (fun _ p => p)
    (fun p q _ _ e => (congrArg (fun a => Prod.mk a p.snd) e.left).trans
      (congrArg (Prod.mk q.fst) e.right))
    (fun _ _ _ _ e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩) (fun p h => ⟨p, h, rfl⟩)

private def total (c : TwoBits → Nat) : Nat :=
  Nat.add (Nat.add (c ⟨.false, .false⟩) (c ⟨.false, .true⟩))
    (Nat.add (c ⟨.true, .false⟩) (c ⟨.true, .true⟩))

private theorem count_bits (T : TwoBits → Bool) :
    HasCount (Eq (α := TwoBits)) (fun a => Eq (T a) .true) (total (indicator T)) :=
  bits_eq (count_bit eqEquivalence (fun x y => Eq (T ⟨x, y⟩) .true) _
    (fun x => count_bool (fun y => T ⟨x, y⟩)))

private theorem count_after_bits {B : Type} {F : B → B → Prop} (hF : Equivalence F)
    (T : TwoBits → B → Prop) (c : TwoBits → Nat) (rest : ∀ a, HasCount F (T a) (c a)) :
    HasCount (Both (Eq (α := TwoBits)) F) (fun p => T p.fst p.snd) (total c) :=
  HasCount.image (bothEquivalence eqEquivalence hF)
    (count_bit (bothEquivalence eqEquivalence hF) (fun x p => T ⟨x, p.fst⟩ p.snd) _
      (fun x => count_bit hF (fun y b => T ⟨x, y⟩ b) _ (fun y => rest ⟨x, y⟩)))
    (fun p => ⟨⟨p.fst, p.snd.fst⟩, p.snd.snd⟩) (fun _ h => h)
    (fun p q _ _ e => ⟨(congrArg (fun a => Prod.mk a p.snd.fst) e.left).trans
      (congrArg (Prod.mk q.fst) e.right.left), e.right.right⟩)
    (fun p q _ _ e =>
      have first : Eq (Prod.mk p.fst p.snd.fst) (Prod.mk q.fst q.snd.fst) := e.left
      ⟨congrArg (fun a : TwoBits => a.fst) first, congrArg (fun a : TwoBits => a.snd) first,
        e.right⟩)
    (fun p h => ⟨⟨p.fst.fst, p.fst.snd, p.snd⟩, h, rfl, hF.refl _⟩)

private theorem count_involutions (G : GroupOps TwoBits (Eq (α := TwoBits))) :
    HasCount G.eqv G.IsInvolution (total (indicator fun a =>
      Bool.and (Bool.not (same a G.one)) (same (G.mul a a) G.one))) :=
  HasCount.congr (count_bits _) (fun _ =>
    ⟨fun h => ⟨(not_same_iff _ _).mp (both h).left, (same_iff _ _).mp (both h).right⟩,
      fun h => join ((not_same_iff _ _).mpr h.left) ((same_iff _ _).mpr h.right)⟩)

/-- Both groups have four elements. -/
theorem hasCard_twoBits : HasCard (Eq (α := TwoBits)) 4 :=
  HasCount.congr (count_bits (fun _ => .true)) (fun _ => ⟨fun _ => True.intro, fun _ => rfl⟩)

/-- The cyclic group with four elements has one involution. -/
theorem cyclicFour_involutions : HasCount cyclicFour.eqv cyclicFour.IsInvolution 1 :=
  count_involutions cyclicFour

/-- The Klein group has three involutions. -/
theorem kleinFour_involutions : HasCount kleinFour.eqv kleinFour.IsInvolution 3 :=
  count_involutions kleinFour

/-- The identity map from the cyclic to the Klein group fails on exactly 16 of the 64 triples. -/
theorem cyclicFour_kleinFour_failures :
    HasCount (SameTriple cyclicFour) (Fails cyclicFour kleinFour (fun a => a)) 16 :=
  have test (x y z : TwoBits) := not_same_iff (cyclicFour.heap.tri x y z) (kleinFour.heap.tri x y z)
  HasCount.congr (count_after_bits (bothEquivalence eqEquivalence eqEquivalence)
      (fun x p => Eq (Bool.not (same (cyclicFour.heap.tri x p.fst p.snd)
        (kleinFour.heap.tri x p.fst p.snd))) .true) _
      (fun x => count_after_bits eqEquivalence (fun y z => Eq (Bool.not
        (same (cyclicFour.heap.tri x y z) (kleinFour.heap.tri x y z))) .true) _
        (fun _ => count_bits _)))
    (fun t => test t.fst t.snd.fst t.snd.snd)

/-- **Both lower bounds for the number of failing triples are attained.** For the identity map from
the cyclic to the Klein group with four elements, `n = 4` elements, `a = 1` and `b = 3`
involutions and `d = 16` failing triples give `n ^ 3 = 4 * d` and `|a - b| * n ^ 2 = 2 * d`. -/
theorem heap_bounds_attained :
    And (IsBijection cyclicFour.eqv kleinFour.eqv (fun a => a) (fun a => a))
      (And (And (HasCard cyclicFour.eqv 4) (And (HasCount cyclicFour.eqv cyclicFour.IsInvolution 1)
          (And (HasCount kleinFour.eqv kleinFour.IsInvolution 3)
            (HasCount (SameTriple cyclicFour) (Fails cyclicFour kleinFour (fun a => a)) 16))))
        (And (Eq (Nat.pow 4 3) (Nat.mul 4 16))
          (Eq (Nat.mul (Nat.add (Nat.sub 1 3) (Nat.sub 3 1)) (Nat.pow 4 2)) (Nat.mul 2 16)))) :=
  ⟨⟨⟨fun _ _ e => e, fun _ _ e => e⟩, fun _ => rfl, fun _ => rfl⟩,
    ⟨hasCard_twoBits, cyclicFour_involutions, kleinFour_involutions,
      cyclicFour_kleinFour_failures⟩, rfl, rfl⟩

end Omega.HeapDiscrepancy

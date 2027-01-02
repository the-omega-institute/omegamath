/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Precedes
public import OmegaMath.Arithmetic.RootIsolation.RealFactorization

/-!
Omega original.

The list of the real roots of a rational polynomial in which every root is repeated by its
multiplicity. Its members are roots, every real root equals one of its members, and the list is in
increasing order.
-/

noncomputable section

@[expose] public section

namespace Omega

open RatioInterval.Sequence (RealNumber Precedes Overlap)

/-! ### Repeated members of a list -/

namespace CoeffList

variable {B : Type}

/-- A member of a list in which `c` is repeated in front of `L` is `c` or a member of `L`. -/
theorem mem_repeated {b c : B} {L : List B} (m : Nat) (h : List.Mem b (repeated c m L)) :
    Or (Eq b c) (List.Mem b L) :=
  Nat.rec (motive := fun m => List.Mem b (repeated c m L) → Or (Eq b c) (List.Mem b L)) Or.inr
    (fun _ ih h => (List.mem_cons.mp h).elim Or.inl ih) m h

/-- Every member of a list with repetitions comes from a pair. -/
theorem exists_of_mem_withMultiplicity {b : B} {L : List (Prod B Nat)}
    (h : List.Mem b (withMultiplicity L)) : Exists fun a => And (List.Mem a L) (Eq a.fst b) :=
  List.rec (motive := fun L => List.Mem b (withMultiplicity L) →
      Exists fun a => And (List.Mem a L) (Eq a.fst b)) (fun h => False.elim (List.not_mem_nil h))
    (fun a L ih h => (mem_repeated a.snd h).elim (fun e => ⟨a, List.Mem.head L, e.symm⟩)
      (fun h => (ih h).elim (fun c hc => ⟨c, List.Mem.tail a hc.left, hc.right⟩))) L h

/-- The members of the later part stay members. -/
theorem mem_repeated_of_mem {b c : B} {L : List B} (m : Nat) (h : List.Mem b L) :
    List.Mem b (repeated c m L) :=
  Nat.rec (motive := fun m => List.Mem b (repeated c m L)) h (fun _ ih => List.Mem.tail c ih) m

/-- The first entry of a pair with a positive number is a member of the list with repetitions. -/
theorem mem_withMultiplicity {a : Prod B Nat} {L : List (Prod B Nat)} (h : List.Mem a L)
    (pos : Nat.lt Nat.zero a.snd) : List.Mem a.fst (withMultiplicity L) :=
  List.rec (motive := fun L => List.Mem a L → List.Mem a.fst (withMultiplicity L))
    (fun h => False.elim (List.not_mem_nil h))
    (fun c L ih h => (List.mem_cons.mp h).elim
      (fun e => Eq.subst (motive := fun c : Prod B Nat =>
          List.Mem a.fst (repeated c.fst c.snd (withMultiplicity L))) e
        (Nat.casesOn (motive := fun m => Nat.lt Nat.zero m →
            List.Mem a.fst (repeated a.fst m (withMultiplicity L))) a.snd
          (fun l => False.elim (Nat.lt_irrefl _ l)) (fun _ _ => List.Mem.head _) pos))
      (fun h => mem_repeated_of_mem c.snd (ih h))) L h

/-- If all earlier pairs are related to all later ones, then in the list with repetitions earlier
members are equal or related to later ones. -/
theorem pairwise_withMultiplicity {R : B → B → Prop} {L : List (Prod B Nat)}
    (h : List.Pairwise (fun a b : Prod B Nat => R a.fst b.fst) L) :
    List.Pairwise (fun b c => Or (Eq b c) (R b c)) (withMultiplicity L) :=
  List.Pairwise.rec (R := fun a b : Prod B Nat => R a.fst b.fst)
    (motive := fun L _ => List.Pairwise (fun b c => Or (Eq b c) (R b c)) (withMultiplicity L))
    List.Pairwise.nil
    (fun {a L} first _ ih =>
      have later : ∀ b, List.Mem b (withMultiplicity L) → Or (Eq a.fst b) (R a.fst b) :=
        fun _ h => (exists_of_mem_withMultiplicity h).elim (fun c hc =>
          Or.inr (Eq.subst (motive := R a.fst) hc.right (first c hc.left)))
      Nat.rec (motive := fun m => List.Pairwise (fun b c => Or (Eq b c) (R b c))
          (repeated a.fst m (withMultiplicity L))) ih
        (fun m ih => List.Pairwise.cons (fun b hb => (mem_repeated m hb).elim
          (fun e => Or.inl e.symm) (later b)) ih) a.snd) h

end CoeffList

/-! ### Repeated roots -/

namespace RatioPolynomial

open CoeffList (Same mem_withMultiplicity exists_of_mem_withMultiplicity pairwise_withMultiplicity)

variable {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))

/-- The members of the list of the repeated real roots are real roots. -/
theorem isRoot_of_mem_repeatedRoots {x : RealNumber} (h : List.Mem x (repeatedRoots p hp)) :
    IsRoot p x.val :=
  (exists_of_mem_withMultiplicity h).elim (fun _ ha =>
    ((mem_rootsWithMultiplicity hp).mp ha.left).elim (fun I hI =>
      Eq.subst (motive := IsRoot p) (hI.right.left.symm.trans (congrArg Subtype.val ha.right))
        ((isRootList_realRoots hp).root _ (List.mem_map.mpr ⟨I, hI.left, rfl⟩))))

/-- Every real root equals a member of the list of the repeated real roots. -/
theorem exists_mem_repeatedRoots {x : Nat → RatioInterval} (h : IsRoot p x) :
    Exists fun y : RealNumber => And (List.Mem y (repeatedRoots p hp)) (Overlap x y.val) :=
  ((isRootList_realRoots hp).complete x h).elim (fun _ hy =>
    (List.mem_map.mp hy.left).elim (fun I hI =>
      have mult := hasMultiplicity_realRoot hp hI.left
      let a : Prod RealNumber Nat := ⟨⟨realRoot p I, mult.isDyadic⟩, multiplicity p I⟩
      have root : IsRoot p (realRoot p I) :=
        (isRootList_realRoots hp).root _ (List.mem_map.mpr ⟨I, hI.left, rfl⟩)
      have pos : Nat.lt Nat.zero (multiplicity p I) :=
        (root.exists_multiplicity hp).elim (fun _ hk =>
          Eq.subst (motive := Nat.lt Nat.zero) (hk.left.unique mult) hk.right.left)
      ⟨a.fst, mem_withMultiplicity (a := a)
          ((mem_rootsWithMultiplicity hp).mpr ⟨I, hI.left, rfl, rfl⟩) pos,
        Eq.subst (motive := Overlap x) hI.right.symm hy.right⟩))

/-- The list of the repeated real roots is in increasing order: an earlier member is the same number
as a later one or precedes it. -/
theorem pairwise_repeatedRoots :
    List.Pairwise (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val))
      (repeatedRoots p hp) :=
  pairwise_withMultiplicity (R := fun x y : RealNumber => Precedes x.val y.val)
    (List.Pairwise.rec (R := fun a b : Prod RealNumber Nat =>
        ∀ j k, FiniteRatio.Lt (a.fst.val j).upper (b.fst.val k).lower)
      (motive := fun L _ => List.Pairwise (fun a b : Prod RealNumber Nat =>
        Precedes a.fst.val b.fst.val) L) List.Pairwise.nil
      (fun first _ ih => List.Pairwise.cons
        (fun b hb => ⟨Nat.zero, first b hb Nat.zero Nat.zero⟩) ih)
      (increasing_rootsWithMultiplicity hp))

end RatioPolynomial

end Omega

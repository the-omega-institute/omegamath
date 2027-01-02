/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.RootFamily
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.SeparatedRoots

/-!
Omega original.

Let `p 0 = 1`, `p 1 = X - a 0` and `p (k + 1) = (X - a k) p k - b k p (k - 1)` with positive
`b 1, ..., b (n - 1)`. Then `p n` has `n` different real roots, and between any two neighbouring
ones there is exactly one root of `p (n - 1)`. Both facts hold for the computed lists of roots.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same coeff IsMonic)
open FiniteRatio (Le Lt Equivalent zero one equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval.Sequence (IsDyadic Overlap Precedes)

/-! ### Lists that separate each other -/

/-- The list is not empty, and `x` precedes its first member. -/
def PrecedesHead (x : Nat → RatioInterval) (Z : List (Nat → RatioInterval)) : Prop :=
  List.casesOn (motive := fun _ => Prop) Z False (fun z _ => Precedes x z)

/-- The list `Z` is longer by one than `X`, and the real numbers in the two lists alternate:
`z 0 < x 0 < z 1 < x 1 < ... < x (k - 1) < z k`. -/
def Interlaces (Z X : List (Nat → RatioInterval)) : Prop :=
  List.rec (motive := fun _ => List (Nat → RatioInterval) → Prop)
    (fun Z => Eq Z.length Nat.zero.succ)
    (fun x _ rest Z => List.casesOn (motive := fun _ => Prop) Z False
      (fun z Z => And (Precedes z x) (And (PrecedesHead x Z) (rest Z)))) X Z

/-- Two families that alternate give lists that alternate. -/
theorem interlaces_family (k : Nat) : ∀ z x : Nat → Nat → RatioInterval,
    (∀ i : Nat, Nat.lt i k → And (Precedes (z i) (x i)) (Precedes (x i) (z i.succ))) →
      Interlaces (family z k.succ) (family x k) :=
  Nat.rec (motive := fun k => ∀ z x : Nat → Nat → RatioInterval,
      (∀ i : Nat, Nat.lt i k → And (Precedes (z i) (x i)) (Precedes (x i) (z i.succ))) →
        Interlaces (family z k.succ) (family x k))
    (fun _ _ _ => rfl)
    (fun k ih z x h => And.intro (h Nat.zero (Nat.succ_pos k)).left
      (And.intro (h Nat.zero (Nat.succ_pos k)).right
        (ih (fun i => z i.succ) (fun i => x i.succ)
          (fun i l => h i.succ (Nat.succ_lt_succ l))))) k

private theorem length_of_sameNumbers (X : List (Nat → RatioInterval)) : ∀ Y,
    SameNumbers X Y → Eq X.length Y.length :=
  List.rec (motive := fun X => ∀ Y, SameNumbers X Y → Eq X.length Y.length)
    (fun Y => List.casesOn (motive := fun Y => SameNumbers List.nil Y →
      Eq (List.length List.nil) Y.length) Y (fun _ => rfl) (fun _ _ h => False.elim h))
    (fun x X ih Y => List.casesOn (motive := fun Y => SameNumbers (List.cons x X) Y →
      Eq (List.cons x X).length Y.length) Y (fun h => False.elim h)
      (fun _ Y h => congrArg Nat.succ (ih Y h.right))) X

private theorem precedesHead_congr {x x' : Nat → RatioInterval} (hx : IsDyadic x)
    (hx' : IsDyadic x') (e : Overlap x x') {Z Z' : List (Nat → RatioInterval)}
    (dZ : ∀ z, List.Mem z Z → IsDyadic z) (dZ' : ∀ z, List.Mem z Z' → IsDyadic z) :
    SameNumbers Z Z' → PrecedesHead x Z → PrecedesHead x' Z' :=
  List.casesOn (motive := fun Z => (∀ z, List.Mem z Z → IsDyadic z) → SameNumbers Z Z' →
      PrecedesHead x Z → PrecedesHead x' Z') Z (fun _ _ h => False.elim h)
    (fun z Z => List.casesOn (motive := fun Z' => (∀ z, List.Mem z Z' → IsDyadic z) →
        (∀ y, List.Mem y (List.cons z Z) → IsDyadic y) → SameNumbers (List.cons z Z) Z' →
        PrecedesHead x (List.cons z Z) → PrecedesHead x' Z') Z' (fun _ _ s _ => False.elim s)
      (fun z' Z' dZ' dZ s h => h.congr hx.nested hx' (dZ z (List.Mem.head Z)).nested
        (dZ' z' (List.Mem.head Z')) e s.left) dZ') dZ

/-- Whether two lists alternate depends only on the real numbers. -/
theorem Interlaces.congr (X : List (Nat → RatioInterval)) : ∀ {X' Z Z'},
    (∀ x, List.Mem x X → IsDyadic x) → (∀ x, List.Mem x X' → IsDyadic x) →
    (∀ z, List.Mem z Z → IsDyadic z) → (∀ z, List.Mem z Z' → IsDyadic z) →
    SameNumbers X X' → SameNumbers Z Z' → Interlaces Z X → Interlaces Z' X' :=
  List.rec (motive := fun X => ∀ {X' Z Z'},
      (∀ x, List.Mem x X → IsDyadic x) → (∀ x, List.Mem x X' → IsDyadic x) →
      (∀ z, List.Mem z Z → IsDyadic z) → (∀ z, List.Mem z Z' → IsDyadic z) →
      SameNumbers X X' → SameNumbers Z Z' → Interlaces Z X → Interlaces Z' X')
    (fun {X' Z Z'} _ _ _ _ s => List.casesOn (motive := fun X' => SameNumbers List.nil X' →
        SameNumbers Z Z' → Interlaces Z List.nil → Interlaces Z' X') X'
      (fun _ t h => (length_of_sameNumbers Z Z' t).symm.trans h)
      (fun _ _ s => False.elim s) s)
    (fun x X ih {X' Z Z'} dX => List.casesOn (motive := fun X' =>
        (∀ x, List.Mem x X' → IsDyadic x) → (∀ z, List.Mem z Z → IsDyadic z) →
        (∀ z, List.Mem z Z' → IsDyadic z) → SameNumbers (List.cons x X) X' →
        SameNumbers Z Z' → Interlaces Z (List.cons x X) → Interlaces Z' X') X'
      (fun _ _ _ s => False.elim s)
      (fun x' X' dX' => List.casesOn (motive := fun Z => (∀ z, List.Mem z Z → IsDyadic z) →
          (∀ z, List.Mem z Z' → IsDyadic z) →
          SameNumbers (List.cons x X) (List.cons x' X') →
          SameNumbers Z Z' → Interlaces Z (List.cons x X) → Interlaces Z' (List.cons x' X')) Z
        (fun _ _ _ _ h => False.elim h)
        (fun z Z dZ => List.casesOn (motive := fun Z' => (∀ z, List.Mem z Z' → IsDyadic z) →
            SameNumbers (List.cons x X) (List.cons x' X') → SameNumbers (List.cons z Z) Z' →
            Interlaces (List.cons z Z) (List.cons x X) → Interlaces Z' (List.cons x' X')) Z'
          (fun _ _ t _ => False.elim t)
          (fun z' Z' dZ' s t h =>
            have hx := dX x (List.Mem.head X)
            have hx' := dX' x' (List.Mem.head X')
            And.intro (h.left.congr (dZ z (List.Mem.head Z)).nested (dZ' z' (List.Mem.head Z'))
                hx.nested hx' t.left s.left)
              (And.intro (precedesHead_congr hx hx' s.left
                  (fun y m => dZ y (List.Mem.tail z m)) (fun y m => dZ' y (List.Mem.tail z' m))
                  t.right h.right.left)
                (ih (fun y m => dX y (List.Mem.tail x m)) (fun y m => dX' y (List.Mem.tail x' m))
                  (fun y m => dZ y (List.Mem.tail z m)) (fun y m => dZ' y (List.Mem.tail z' m))
                  s.right t.right h.right.right)))))) X

/-! ### The roots of a chain -/

/-- A monic polynomial of degree `n` is not zero and has the degree `n`. -/
theorem degree_of_isMonic {p : List FiniteRatio} {n : Nat} (h : IsMonic rationalRing p n) :
    And (Not (Same ratios p List.nil)) (Eq (degree p) n) :=
  have top : Not (Equivalent (coeff ratios p n) zero) := fun z =>
    rationalFieldLaws.one_ne_zero (equivalent_trans (equivalent_symm h.top) z)
  And.intro (fun z => top (z n))
    (congrArg Nat.pred (CoeffList.size_eq_succ ratiosLaws fieldTest top h.above))

private theorem separatedRoots_zero (a b : Nat → FiniteRatio)
    (x : Nat → Nat → RatioInterval) :
    SeparatedRoots (chainBefore a b Nat.zero) (chain a b Nat.zero) Nat.zero x :=
  have unit : ∀ t, Equivalent one (value (chain a b Nat.zero) t) := fun t =>
    equivalent_symm (value_one t)
  have unit' : ∀ t, Equivalent one ((alternating Nat.zero).mul (value (chain a b Nat.zero) t)) :=
    fun t => equivalent_trans (unit t) (rationalRingLaws.symm (rationalRingLaws.one_mul _))
  have small : Le (FiniteRatio.abs zero) one := FiniteRatio.le_congr
    (equivalent_symm (FiniteRatio.abs_of_nonneg (FiniteRatio.le_refl zero))) (equivalent_refl _)
    FiniteRatio.zero_le_one
  SeparatedRoots.mk (fun i l => False.elim (Nat.not_succ_le_zero i l))
    (fun i l => False.elim (Nat.not_succ_le_zero i.succ l))
    (fun i j e => False.elim (Nat.succ_ne_zero (i.add j) ((Nat.succ_add i j).symm.trans e)))
    (Exists.intro zero (fun t _ => And.intro
      (FiniteRatio.lt_congr (equivalent_refl _) (unit t) FiniteRatio.zero_lt_one)
      (FiniteRatio.le_congr (equivalent_refl _) (unit t) small)))
    (Exists.intro zero (fun t _ => And.intro
      (FiniteRatio.lt_congr (equivalent_refl _) (unit' t) FiniteRatio.zero_lt_one)
      (FiniteRatio.le_congr (equivalent_refl _) (unit' t) small)))

private theorem chain_step (a b : Nat → FiniteRatio) (n : Nat)
    (h : ∀ k, Nat.lt Nat.zero k → Nat.lt k n.succ → Lt zero (b k))
    {x : Nat → Nat → RatioInterval}
    (hx : SeparatedRoots (chainBefore a b n) (chain a b n) n x) :
    Exists (fun z => And (SeparatedRoots (chain a b n) (chain a b n.succ) n.succ z)
      (∀ i : Nat, Nat.lt i n → And (Precedes (z i) (x i)) (Precedes (x i) (z i.succ)))) :=
  hx.step (a n) (fun l => h n l (Nat.lt_succ_self n))
    (degree_of_isMonic (isMonic_chain a b n.succ)).left
    (boundedBelow_wronskian_chain a b n (fun j l => h j.succ (Nat.succ_pos j)
      (Nat.succ_lt_succ l)))

/-- If `b 1, ..., b (n - 1)` are positive, then the member with the index `n` of the chain has `n`
separated real roots. -/
theorem exists_separatedRoots_chain (a b : Nat → FiniteRatio) (n : Nat)
    (h : ∀ k, Nat.lt Nat.zero k → Nat.lt k n → Lt zero (b k)) :
    Exists (SeparatedRoots (chainBefore a b n) (chain a b n) n) :=
  Nat.rec (motive := fun n => (∀ k, Nat.lt Nat.zero k → Nat.lt k n → Lt zero (b k)) →
      Exists (SeparatedRoots (chainBefore a b n) (chain a b n) n))
    (fun _ => Exists.intro (fun _ _ => RatioInterval.point zero) (separatedRoots_zero a b _))
    (fun n ih h => (ih (fun k p l => h k p (Nat.le.step l))).elim (fun _ hx =>
      (chain_step a b n h hx).elim (fun z hz => Exists.intro z hz.left))) n h

private theorem SeparatedRoots.sameNumbers {q p : List FiniteRatio} {n : Nat}
    {x : Nat → Nat → RatioInterval} (h : SeparatedRoots q p n x) {f : List FiniteRatio}
    (hf : Not (Same ratios f List.nil)) (e : Same ratios f p) (d : Eq (degree f) n) :
    And (∀ y, List.Mem y (family x n) → IsRoot f y)
      (And (Eq (realRoots f hf).length (degree f))
        (SameNumbers (family x n) (List.map (realRoot f) (realRoots f hf)))) :=
  have roots : ∀ y, List.Mem y (family x n) → IsRoot f y := fun _ m =>
    (mem_family n x m).elim (fun i hi => Eq.subst (motive := IsRoot f) hi.right.symm
      ((h.root i hi.left).of_same (polynomialsLaws.symm e)))
  And.intro roots (sameNumbers_realRoots hf roots
    (pairwise_family n x (fun i l => (h.root i l).isDyadic) h.order)
    (Nat.le_of_eq (d.trans (length_family n x).symm)))

/-- **As many real roots as the degree.** If a polynomial `p` is the member with the index `n` of a
chain `p (k + 1) = (X - a k) p k - b k p (k - 1)` with positive `b 1, ..., b (n - 1)`, then its
degree is `n`, and it has `n` different real roots: the computed list has `n` members. -/
theorem length_realRoots_chain {a b : Nat → FiniteRatio} {n : Nat}
    (h : ∀ k, Nat.lt Nat.zero k → Nat.lt k n → Lt zero (b k)) {p : List FiniteRatio}
    (hp : Not (Same ratios p List.nil)) (e : Same ratios p (chain a b n)) :
    And (Eq (degree p) n) (Eq (realRoots p hp).length n) :=
  have d : Eq (degree p) n := (FieldPolynomial.degree_congr fieldTest rationalFieldLaws e).trans
    (degree_of_isMonic (isMonic_chain a b n)).right
  And.intro d ((exists_separatedRoots_chain a b n h).elim (fun _ hx =>
    (hx.sameNumbers hp e d).right.left.trans d))

/-- **The roots of two neighbouring members separate each other.** For positive `b 1, ..., b n` the
computed real roots of the members with the indices `n + 1` and `n` of the chain alternate strictly,
beginning and ending with a root of the member of higher degree. -/
theorem interlaces_realRoots_chain {a b : Nat → FiniteRatio} {n : Nat}
    (h : ∀ k, Nat.lt Nat.zero k → Nat.lt k n.succ → Lt zero (b k)) {p r : List FiniteRatio}
    (hp : Not (Same ratios p List.nil)) (ep : Same ratios p (chain a b n))
    (hr : Not (Same ratios r List.nil)) (er : Same ratios r (chain a b n.succ)) :
    Interlaces (List.map (realRoot r) (realRoots r hr)) (List.map (realRoot p) (realRoots p hp)) :=
  have h' : ∀ k, Nat.lt Nat.zero k → Nat.lt k n → Lt zero (b k) :=
    fun k p l => h k p (Nat.le.step l)
  (exists_separatedRoots_chain a b n h').elim (fun x hx => (chain_step a b n h hx).elim
    (fun z hz =>
      have sx := hx.sameNumbers hp ep (length_realRoots_chain h' hp ep).left
      have sz := hz.left.sameNumbers hr er (length_realRoots_chain h hr er).left
      Interlaces.congr (family x n) (fun y m => (sx.left y m).isDyadic)
        (fun y m => ((isRootList_realRoots hp).root y m).isDyadic)
        (fun y m => (sz.left y m).isDyadic)
        (fun y m => ((isRootList_realRoots hr).root y m).isDyadic)
        sx.right.right sz.right.right (interlaces_family n z x hz.right)))

end Omega.RatioPolynomial

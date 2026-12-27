/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Group.Relational
public import OmegaMath.Data.Finite.Classes

/-!
Omega original.

Counts in finite groups: a subgroup and its cosets, the kernel and the image of a homomorphism,
and the doubles and the elements of order at most two of a commutative group. Cosets are counted
as elements up to the relation of lying in the same coset, so no quotient type is needed.
-/

noncomputable section

@[expose] public section

namespace Omega.GroupOps.Laws

open FiniteCount

variable {A : Type u} {B : Type v} {r : A → A → Prop} {s : B → B → Prop} {G : GroupOps A r}
  {H : GroupOps B s}

/-- A common right factor can be cancelled. -/
theorem mul_right_cancel (law : G.Laws) {a b c : A} (h : G.eqv (G.mul a c) (G.mul b c)) :
    G.eqv a b :=
  law.trans (law.symm (law.mul_inv_cancel_right a c))
    (law.trans (law.mul_congr_left h (G.inv c)) (law.mul_inv_cancel_right b c))

private theorem equivalence_eqv (law : G.Laws) : Equivalence G.eqv :=
  ⟨law.refl, law.symm, law.trans⟩

/-! ### Subgroups and cosets -/

section

variable (law : G.Laws) {N : A → Prop}
  (h : And (∀ a b, G.eqv a b → N a → N b) (And (N G.one)
    (And (∀ a b, N a → N b → N (G.mul a b)) (∀ a, N a → N (G.inv a)))))
include law h

/-- Lying in the same left coset `a · N` of a subgroup is an equivalence relation. -/
theorem leftCosetEquivalence : Equivalence (fun a b => N (G.mul (G.inv a) b)) :=
  have step (a b c : A) : G.eqv (G.mul (G.mul (G.inv a) b) (G.mul (G.inv b) c))
      (G.mul (G.inv a) c) :=
    law.trans (law.mul_assoc _ _ _) (law.mul_congr_right _ (law.mul_inv_cancel_left b c))
  ⟨fun a => h.left _ _ (law.symm (law.inv_mul a)) h.right.left,
    fun {a b} n => h.left _ _ (law.symm (law.eq_inv_of_mul_eq_one
      (law.trans (step a b a) (law.inv_mul a)))) (h.right.right.right _ n),
    fun n m => h.left _ _ (step _ _ _) (h.right.right.left _ _ n m)⟩

/-- Lying in the same right coset `N · a` of a subgroup is an equivalence relation. -/
theorem rightCosetEquivalence : Equivalence (fun a b => N (G.mul a (G.inv b))) :=
  have step (a b c : A) : G.eqv (G.mul (G.mul a (G.inv b)) (G.mul b (G.inv c)))
      (G.mul a (G.inv c)) :=
    law.trans (law.mul_assoc _ _ _) (law.mul_congr_right _ (law.inv_mul_cancel_left b _))
  ⟨fun a => h.left _ _ (law.symm (law.mul_inv a)) h.right.left,
    fun {a b} n => h.left _ _ (law.symm (law.eq_inv_of_mul_eq_one
      (law.trans (step a b a) (law.mul_inv a)))) (h.right.right.right _ n),
    fun n m => h.left _ _ (step _ _ _) (h.right.right.left _ _ n m)⟩

/-- **The size of a group is the size of a subgroup times the number of left cosets.** The
subgroup is a property that respects the comparison, holds for the unit and is kept by products
and inverses; it need not be normal. Left cosets are counted as elements up to `a⁻¹ · b ∈ N`. -/
theorem hasCard_of_left_cosets {k m : Nat} (size : HasCount G.eqv N k)
    (cosets : HasCard (fun a b => N (G.mul (G.inv a) b)) m) : HasCard G.eqv (Nat.mul k m) :=
  Eq.subst (motive := HasCard G.eqv) (Nat.mul_comm m k)
    (HasCard.of_classes law.equivalence_eqv (law.leftCosetEquivalence h)
      (fun a _ e => h.left _ _ (law.trans (law.symm (law.inv_mul a)) (law.mul_congr_right _ e))
        h.right.left) cosets
      (fun a => HasCount.image law.equivalence_eqv size (G.mul a)
        (fun x n => h.left _ _ (law.symm (law.inv_mul_cancel_left a x)) n)
        (fun _ _ _ _ e => law.mul_congr_right a e) (fun _ _ _ _ e => law.mul_left_cancel e)
        (fun b n => ⟨G.mul (G.inv a) b, n, law.symm (law.mul_inv_cancel_left a b)⟩)))

/-- **The size of a group is the size of a subgroup times the number of right cosets.** The
subgroup need not be normal. Right cosets are counted as elements up to `a · b⁻¹ ∈ N`; in additive
notation this says that the difference of `a` and `b` lies in the subgroup. -/
theorem hasCard_of_right_cosets {k m : Nat} (size : HasCount G.eqv N k)
    (cosets : HasCard (fun a b => N (G.mul a (G.inv b))) m) : HasCard G.eqv (Nat.mul k m) :=
  Eq.subst (motive := HasCard G.eqv) (Nat.mul_comm m k)
    (HasCard.of_classes law.equivalence_eqv (law.rightCosetEquivalence h)
      (fun _ b e => h.left _ _ (law.symm (law.trans (law.mul_congr_left e _) (law.mul_inv b)))
        h.right.left) cosets
      (fun a => HasCount.image law.equivalence_eqv size (fun x => G.mul x a)
        (fun x n => h.left _ _ (law.symm (law.trans (law.mul_congr_right a (law.mul_inv_rev x a))
          (law.mul_inv_cancel_left a _))) (h.right.right.right x n))
        (fun _ _ _ _ e => law.mul_congr_left e a) (fun _ _ _ _ e => law.mul_right_cancel e)
        (fun b n => ⟨G.mul b (G.inv a), (law.rightCosetEquivalence h).symm n,
          law.symm (law.inv_mul_cancel_right b a)⟩)))

/-- **A subgroup of a finite group divides its size.** If membership in the subgroup is decided,
the subgroup has a size `k`, there are equally many left and right cosets, say `m`, and the group
has `k * m` elements. -/
theorem exists_coset_count {n : Nat} (hA : HasCard G.eqv n)
    (decided : ∀ a, Or (N a) (Not (N a))) :
    Exists fun k => Exists fun m => And (Eq n (Nat.mul k m)) (And (HasCount G.eqv N k)
      (And (HasCard (fun a b => N (G.mul (G.inv a) b)) m)
        (HasCard (fun a b => N (G.mul a (G.inv b))) m))) :=
  let ⟨k, _, size⟩ := HasCard.count law.equivalence_eqv hA h.left decided
  let ⟨m, _, left⟩ := HasCount.exists_classes (law.leftCosetEquivalence h)
    (fun a _ e => h.left _ _ (law.trans (law.symm (law.inv_mul a)) (law.mul_congr_right _ e))
      h.right.left) hA (fun _ _ _ _ => decided _)
  let ⟨m', _, right⟩ := HasCount.exists_classes (law.rightCosetEquivalence h)
    (fun _ b e => h.left _ _ (law.symm (law.trans (law.mul_congr_left e _) (law.mul_inv b)))
      h.right.left) hA (fun _ _ _ _ => decided _)
  have byLeft := HasCount.unique law.equivalence_eqv hA (law.hasCard_of_left_cosets h size left)
  have byRight := HasCount.unique law.equivalence_eqv hA
    (law.hasCard_of_right_cosets h size right)
  have same : Eq m' m := Nat.eq_of_mul_eq_mul_left (size.pos_iff.mpr ⟨G.one, h.right.left⟩)
    (byRight.symm.trans byLeft)
  ⟨k, m, byLeft, size, left, Eq.subst (motive := HasCard _) same right⟩

end

/-! ### Kernel and image -/

section

variable (law : G.Laws) (law' : H.Laws) {f : A → B}
  (hom : And (∀ a b, G.eqv a b → H.eqv (f a) (f b))
    (∀ a b, H.eqv (f (G.mul a b)) (H.mul (f a) (f b))))
include law law' hom

/-- **The size of a group is the size of the kernel times the size of the image of a
homomorphism**, the image being counted as the elements of the source up to having the same
value. -/
theorem hasCard_of_kernel_image {k m : Nat}
    (kernel : HasCount G.eqv (fun a => H.eqv (f a) H.one) k)
    (image : HasCard (fun a b => H.eqv (f a) (f b)) m) : HasCard G.eqv (Nat.mul k m) :=
  Eq.subst (motive := HasCard G.eqv) (Nat.mul_comm m k)
    (HasCard.of_classes law.equivalence_eqv (sameValueEquivalence law'.equivalence_eqv f)
      hom.left image
      (fun a => HasCount.image law.equivalence_eqv kernel (G.mul a)
        (fun x e => law'.symm (law'.trans (hom.right a x)
          (law'.trans (law'.mul_congr_right _ e) (law'.mul_one _))))
        (fun _ _ _ _ e => law.mul_congr_right a e) (fun _ _ _ _ e => law.mul_left_cancel e)
        (fun b e => ⟨G.mul (G.inv a) b, law'.mul_left_cancel (a := f a)
            (law'.trans (law'.symm (hom.right a _))
              (law'.trans (hom.left _ _ (law.mul_inv_cancel_left a b))
                (law'.trans (law'.symm e) (law'.symm (law'.mul_one _))))),
          law.symm (law.mul_inv_cancel_left a b)⟩)))

/-- **The size of a group is the size of the kernel times the size of the image of a
homomorphism**, the image being counted as the elements of the target that are values. -/
theorem hasCard_of_kernel_range {k m : Nat}
    (kernel : HasCount G.eqv (fun a => H.eqv (f a) H.one) k)
    (range : HasCount H.eqv (fun b => Exists fun a => H.eqv (f a) b) m) :
    HasCard G.eqv (Nat.mul k m) :=
  law.hasCard_of_kernel_image law' hom kernel
    ((hasCount_range_iff law'.equivalence_eqv f).mp range)

/-- On a finite group both numbers exist when related elements of the target can be told from
unrelated ones. -/
theorem exists_kernel_range_count {n : Nat} (hA : HasCard G.eqv n)
    (decided : ∀ a b, Or (H.eqv a b) (Not (H.eqv a b))) :
    Exists fun k => Exists fun m => And (Eq n (Nat.mul k m))
      (And (HasCount G.eqv (fun a => H.eqv (f a) H.one) k)
        (HasCount H.eqv (fun b => Exists fun a => H.eqv (f a) b) m)) :=
  let ⟨k, _, kernel⟩ := HasCard.count law.equivalence_eqv (Q := fun a => H.eqv (f a) H.one) hA
    (fun _ _ e z => law'.trans (law'.symm (hom.left _ _ e)) z) (fun _ => decided _ _)
  let ⟨m, _, image⟩ := HasCount.exists_classes (sameValueEquivalence law'.equivalence_eqv f)
    hom.left hA (fun _ _ _ _ => decided _ _)
  ⟨k, m, HasCount.unique law.equivalence_eqv hA
      (law.hasCard_of_kernel_image law' hom kernel image), kernel,
    (hasCount_range_iff law'.equivalence_eqv f).mpr image⟩

end

/-! ### Doubles in a commutative group -/

section

variable (law : G.Laws) (comm : ∀ a b, G.eqv (G.mul a b) (G.mul b a))
include law comm

/-- In a commutative group doubling, written `a · a`, is a homomorphism. -/
theorem double_hom : And (∀ a b, G.eqv a b → G.eqv (G.mul a a) (G.mul b b))
    (∀ a b, G.eqv (G.mul (G.mul a b) (G.mul a b)) (G.mul (G.mul a a) (G.mul b b))) :=
  ⟨fun _ _ e => law.mul_congr e e, fun a b => law.trans (law.mul_assoc a b _)
    (law.trans (law.mul_congr_right a (law.trans (law.symm (law.mul_assoc b a b))
      (law.trans (law.mul_congr_left (comm b a) b) (law.mul_assoc a b b))))
      (law.symm (law.mul_assoc a a _)))⟩

private theorem doubles_subgroup :
    And (∀ a b, G.eqv a b → (Exists fun x => G.eqv a (G.mul x x)) →
        Exists fun x => G.eqv b (G.mul x x))
      (And (Exists fun x => G.eqv G.one (G.mul x x))
        (And (∀ a b, (Exists fun x => G.eqv a (G.mul x x)) →
            (Exists fun x => G.eqv b (G.mul x x)) → Exists fun x => G.eqv (G.mul a b) (G.mul x x))
          (∀ a, (Exists fun x => G.eqv a (G.mul x x)) →
            Exists fun x => G.eqv (G.inv a) (G.mul x x)))) :=
  ⟨fun _ _ e ⟨x, d⟩ => ⟨x, law.trans (law.symm e) d⟩, ⟨G.one, law.symm (law.one_mul _)⟩,
    fun _ _ ⟨x, d⟩ ⟨y, e⟩ => ⟨G.mul x y, law.trans (law.mul_congr d e)
      (law.symm ((law.double_hom comm).right x y))⟩,
    fun _ ⟨x, d⟩ => ⟨G.inv x, law.trans (law.inv_congr d) (law.mul_inv_rev x x)⟩⟩

/-- **A commutative group has as many elements as pairs of an element with zero double and a
double.** In additive notation: if `t` elements satisfy `2a = 0` and `d` elements have the form
`2x`, the group has `t * d` elements. -/
theorem hasCard_of_doubles {t d : Nat}
    (torsion : HasCount G.eqv (fun a => G.eqv (G.mul a a) G.one) t)
    (doubles : HasCount G.eqv (fun a => Exists fun x => G.eqv a (G.mul x x)) d) :
    HasCard G.eqv (Nat.mul t d) :=
  law.hasCard_of_kernel_range law (law.double_hom comm) torsion
    (doubles.congr (fun _ => ⟨fun ⟨x, e⟩ => ⟨x, law.symm e⟩, fun ⟨x, e⟩ => ⟨x, law.symm e⟩⟩))

/-- **In a finite commutative group the classes modulo the doubles are as many as the elements
with zero double.** All three numbers exist: `t` elements satisfy `2a = 0`, `d` elements are
doubles, the group has `t * d` elements, and there are `t` elements up to differing by a
double. -/
theorem exists_double_count {n : Nat} (hA : HasCard G.eqv n) :
    Exists fun t => Exists fun d => And (Eq n (Nat.mul t d))
      (And (HasCount G.eqv (fun a => G.eqv (G.mul a a) G.one) t)
        (And (HasCount G.eqv (fun a => Exists fun x => G.eqv a (G.mul x x)) d)
          (HasCard (fun a b => Exists fun x => G.eqv (G.mul a (G.inv b)) (G.mul x x)) t))) :=
  have decided (a b : A) : Or (G.eqv a b) (Not (G.eqv a b)) :=
    HasCount.rel_or_not law.equivalence_eqv hA True.intro True.intro
  have double (a : A) : Or (Exists fun x => G.eqv a (G.mul x x))
      (Not (Exists fun x => G.eqv a (G.mul x x))) :=
    match HasCount.exists_or_forall law.equivalence_eqv hA (Q := fun x => G.eqv a (G.mul x x))
        (S := fun x => Not (G.eqv a (G.mul x x)))
        (fun _ _ e no d => no (law.trans d (law.symm (law.mul_congr e e))))
        (fun _ _ => decided _ _) with
    | .inl ⟨x, _, e⟩ => .inl ⟨x, e⟩
    | .inr no => .inr (fun ⟨x, e⟩ => no x True.intro e)
  let ⟨t, _, torsion⟩ := HasCard.count law.equivalence_eqv
    (Q := fun a => G.eqv (G.mul a a) G.one) hA
    (fun _ _ e z => law.trans (law.symm (law.mul_congr e e)) z) (fun _ => decided _ _)
  let ⟨d, m, whole, doubles, _, cosets⟩ :=
    law.exists_coset_count (law.doubles_subgroup comm) hA double
  have total := HasCount.unique law.equivalence_eqv hA (law.hasCard_of_doubles comm torsion doubles)
  have same : Eq m t := Nat.eq_of_mul_eq_mul_left
    (doubles.pos_iff.mpr ⟨G.one, (law.doubles_subgroup comm).right.left⟩)
    (whole.symm.trans (total.trans (Nat.mul_comm t d)))
  ⟨t, d, total, torsion, doubles, Eq.subst (motive := HasCard _) same cosets⟩

/-- **The classes modulo the doubles and the elements with zero double have the same count.** In a
finite commutative group, for every `t`, there are `t` elements up to differing by a double if and
only if `t` elements satisfy `2a = 0`. -/
theorem hasCard_mod_doubles_iff {n : Nat} (hA : HasCard G.eqv n) {t : Nat} :
    Iff (HasCard (fun a b => Exists fun x => G.eqv (G.mul a (G.inv b)) (G.mul x x)) t)
      (HasCount G.eqv (fun a => G.eqv (G.mul a a) G.one) t) :=
  let ⟨_, _, _, torsion, _, classes⟩ := law.exists_double_count comm hA
  ⟨fun h => Eq.subst (motive := HasCount _ _) (HasCount.unique
      (law.rightCosetEquivalence (law.doubles_subgroup comm)) classes h) torsion,
    fun h => Eq.subst (motive := HasCard _)
      (HasCount.unique law.equivalence_eqv torsion h) classes⟩

end

end Omega.GroupOps.Laws

/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Combinatorics.FiniteHeap.SymmetricThree

/-!
Omega original.

Two positive semidefinite kernels on the six permutations of three letters that take a negative
value and satisfy every other comparison law. One factors through four rational coordinates and the
other through five, so neither the rank bound nor the classification at rank five holds without
the assumption that the kernel is nonnegative.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteHeap.Perm

open KernelRank (Row)

/-- The kernel with the reading `v n / (d + 1)` at two permutations with `n` common values. -/
def valueKernel (v : Nat → Int) (d : Nat) (g h : Perm) : FiniteRatio := ⟨v (agreements g h), d⟩

private theorem value_congr (v : Nat → Int) (d : Nat) {g h g' h' : Perm}
    (e : Eq (agreements g h) (agreements g' h')) :
    (valueKernel v d g h).Equivalent (valueKernel v d g' h') :=
  Eq.subst (motive := fun n : Nat => (valueKernel v d g h).Equivalent ⟨v n, d⟩) e
    (FiniteRatio.equivalent_refl (valueKernel v d g h))

/-- A kernel that depends on the number of common values satisfies the signed comparison laws
when it is one exactly at three common values and zero at some pair. -/
theorem signedComparisonLaws (v : Nat → Int) (d : Nat)
    (one : ∀ n, Iff (Eq (v n) (Int.ofNat d.succ)) (Eq n Nat.zero.succ.succ.succ))
    (g h : Perm) (zero : Eq (v (agreements g h)) Int.zero) :
    SignedComparisonLaws op (valueKernel v d) where
  heap := comparison.heap
  symm g h := value_congr v d (agreements_symm g h)
  one_iff g h :=
    have left := Int.mul_one (v (agreements g h))
    have right := Int.one_mul (Int.ofNat d.succ)
    Iff.intro (fun e => (agreements_eq_three_iff g h).mp
        ((one (agreements g h)).mp (left.symm.trans (Eq.trans e right))))
      (fun e => left.trans (((one (agreements g h)).mpr
        ((agreements_eq_three_iff g h).mpr e)).trans right.symm))
  right g h u w := value_congr v d ((agreements_right w (mul g (inv u)) (mul h (inv u))).trans
    (agreements_right (inv u) g h))
  left g h u w := value_congr v d (agreements_left (mul u (inv w)) g h)
  zero_value := Exists.intro g (Exists.intro h
    (FiniteRatio.equivalent_zero_iff_num_eq_zero.mpr zero))
  noncommutative := comparison.noncommutative

/-- One less than the number of common values. -/
def lessOne (n : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) Int.one.neg (fun k _ => Int.ofNat k) n

/-- The number of common values with the sign changed at one. -/
def flipOne (n : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) Int.zero (fun k _ => Nat.rec (motive := fun _ => Int)
    Int.one.neg (fun j _ => Int.ofNat j.succ.succ) k) n

private theorem lessOne_iff (n : Nat) :
    Iff (Eq (lessOne n) (Int.ofNat Nat.zero.succ.succ)) (Eq n Nat.zero.succ.succ.succ) :=
  Iff.intro (Nat.rec (motive := fun n => Eq (lessOne n) (Int.ofNat Nat.zero.succ.succ) →
      Eq n Nat.zero.succ.succ.succ) (fun e => Int.noConfusion e)
    (fun _ _ e => congrArg Nat.succ (Int.ofNat_inj.mp e)) n) (fun e => congrArg lessOne e)

private theorem flipOne_iff (n : Nat) :
    Iff (Eq (flipOne n) (Int.ofNat Nat.zero.succ.succ.succ)) (Eq n Nat.zero.succ.succ.succ) :=
  let three := Nat.zero.succ.succ.succ
  Iff.intro (Nat.rec (motive := fun n => Eq (flipOne n) (Int.ofNat three) → Eq n three)
    (fun e => Int.ofNat_inj.mp e)
    (fun k _ => Nat.rec (motive := fun k => Eq (flipOne k.succ) (Int.ofNat three) →
        Eq k.succ three) (fun e => Int.noConfusion e) (fun _ _ e => Int.ofNat_inj.mp e) k) n)
    (fun e => congrArg flipOne e)

/-- Three times the permutation matrix minus the matrix of ones. -/
def centeredEntries (g : Perm) : Nat → FiniteRatio :=
  let o := FiniteRatio.one.neg
  let e := FiniteRatio.one.add FiniteRatio.one
  let row := fun a b c d f g h i j : FiniteRatio =>
    (Row.cons a (.cons b (.cons c (.cons d (.cons f (.cons g (.cons h (.cons i
      (.cons j .nil))))))))).get FiniteRatio.zero
  Perm.rec (motive := fun _ => Nat → FiniteRatio)
    (row e o o o e o o o e)
    (row o e o e o o o o e)
    (row e o o o o e o e o)
    (row o e o o o e e o o)
    (row o o e e o o o e o)
    (row o o e o e o e o o) g

/-- The permutation matrix times the sign of the permutation. -/
def signedEntries (g : Perm) (k : Nat) : FiniteRatio :=
  let e := entries g k
  Perm.rec (motive := fun _ => FiniteRatio) e e.neg e.neg e e e.neg g

/-- The coordinates in the basis `1, s, t, st` for `lessOne`. -/
def fourCoordinates (g : Perm) : Nat → Int :=
  let o := Int.zero
  let e := Int.one
  let row := fun a b c d : Int => (Row.cons a (.cons b (.cons c (.cons d .nil)))).get Int.zero
  Perm.rec (motive := fun _ => Nat → Int) (row e o o o) (row o e o o) (row o o e o)
    (row o o o e) (row e.neg o o e.neg) (row o e.neg e.neg o) g

/-- The coordinates in the basis `1, s, t, st, ts` for `flipOne`. -/
def signedCoordinates (g : Perm) : Nat → Int :=
  let o := Int.zero
  let e := Int.one
  let row := fun a b c d f : Int =>
    (Row.cons a (.cons b (.cons c (.cons d (.cons f .nil))))).get Int.zero
  Perm.rec (motive := fun _ => Nat → Int) (row e o o o o) (row o e o o o) (row o o e o o)
    (row o o o e o) (row o o o o e) (row e.neg e.neg e.neg e.neg e.neg) g

/-- The kernel with values one, zero and minus one half. -/
def fourKernel : Perm → Perm → FiniteRatio := valueKernel lessOne Nat.zero.succ

/-- The kernel with values one, minus one third and zero. -/
def signedKernel : Perm → Perm → FiniteRatio := valueKernel flipOne Nat.zero.succ.succ

private def seventeen : Nat :=
  let four := Nat.zero.succ.succ.succ.succ
  (four.mul four).succ

private theorem negative_ne (n : Nat) :
    Not ((signedKernel id s).Equivalent ⟨Int.ofNat n, Nat.zero.succ.succ⟩) := fun e =>
  have nonneg : FiniteRatio.Le FiniteRatio.zero (signedKernel id s) :=
    FiniteRatio.le_trans (FiniteRatio.zero_le_iff_num_nonneg.mpr (Int.NonNeg.mk n))
      (FiniteRatio.ge_of_equivalent e)
  Int.NonNeg.rec (motive := fun a _ => Eq a Int.one.neg → False)
    (fun _ e => Int.noConfusion e) (FiniteRatio.zero_le_iff_num_nonneg.mp nonneg) rfl

/-- The first kernel satisfies the signed comparison laws. -/
theorem fourKernel_laws : SignedComparisonLaws op fourKernel :=
  signedComparisonLaws lessOne Nat.zero.succ lessOne_iff id s rfl

/-- The second kernel satisfies the signed comparison laws. -/
theorem signedKernel_laws : SignedComparisonLaws op signedKernel :=
  signedComparisonLaws flipOne Nat.zero.succ.succ flipOne_iff id st rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem fourKernel_features : ∀ g h : Perm, (fourKernel g h).Equivalent
    (FiniteRatio.mul ⟨Int.one, seventeen⟩
      (FactorRank.sum rationalRing (fun k => (centeredEntries g k).mul (centeredEntries h k))
        Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ)) :=
  (all
    (all rfl rfl rfl rfl rfl rfl)
    (all rfl rfl rfl rfl rfl rfl)
    (all rfl rfl rfl rfl rfl rfl)
    (all rfl rfl rfl rfl rfl rfl)
    (all rfl rfl rfl rfl rfl rfl)
    (all rfl rfl rfl rfl rfl rfl))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem signedKernel_features : ∀ g h : Perm, (signedKernel g h).Equivalent
    (FiniteRatio.mul ⟨Int.one, Nat.zero.succ.succ⟩
      (FactorRank.sum rationalRing (fun k => (signedEntries g k).mul (signedEntries h k))
        Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ)) :=
  (all
    (all rfl rfl rfl rfl rfl rfl)
    (all rfl rfl rfl rfl rfl rfl)
    (all rfl rfl rfl rfl rfl rfl)
    (all rfl rfl rfl rfl rfl rfl)
    (all rfl rfl rfl rfl rfl rfl)
    (all rfl rfl rfl rfl rfl rfl))

/-- The first kernel is positive semidefinite. -/
theorem fourKernel_positive : ∀ (n : Nat) (x : Nat → Perm) (c : Nat → FiniteRatio),
    FiniteRatio.Le FiniteRatio.zero (quadraticForm fourKernel n x c) :=
  quadraticForm_nonneg fourKernel _ (FiniteRatio.zero_le_iff_num_nonneg.mpr
    (Int.NonNeg.mk Nat.zero.succ)) _ centeredEntries fourKernel_features

/-- The second kernel is positive semidefinite. -/
theorem signedKernel_positive : ∀ (n : Nat) (x : Nat → Perm) (c : Nat → FiniteRatio),
    FiniteRatio.Le FiniteRatio.zero (quadraticForm signedKernel n x c) :=
  quadraticForm_nonneg signedKernel _ (FiniteRatio.zero_le_iff_num_nonneg.mpr
    (Int.NonNeg.mk Nat.zero.succ)) _ signedEntries signedKernel_features

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The first kernel factors through four rational coordinates. -/
theorem fourKernel_factorsThrough : KernelRank.FactorsThrough
    (fun g h => (fourKernel g h).toRatio) Nat.zero.succ.succ.succ.succ :=
  KernelRank.factorsThrough_of_integer _ fourCoordinates
    (fun h k => lessOne (agreements (decode k) h)) (fun _ => Nat.zero)
    (fun _ => Nat.zero.succ) _
    (all
      (all rfl rfl rfl rfl rfl rfl)
      (all rfl rfl rfl rfl rfl rfl)
      (all rfl rfl rfl rfl rfl rfl)
      (all rfl rfl rfl rfl rfl rfl)
      (all rfl rfl rfl rfl rfl rfl)
      (all rfl rfl rfl rfl rfl rfl))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The second kernel factors through five rational coordinates. -/
theorem signedKernel_factorsThrough : KernelRank.FactorsThrough
    (fun g h => (signedKernel g h).toRatio) Nat.zero.succ.succ.succ.succ.succ :=
  KernelRank.factorsThrough_of_integer _ signedCoordinates
    (fun h k => flipOne (agreements (decode k) h)) (fun _ => Nat.zero)
    (fun _ => Nat.zero.succ.succ) _
    (all
      (all rfl rfl rfl rfl rfl rfl)
      (all rfl rfl rfl rfl rfl rfl)
      (all rfl rfl rfl rfl rfl rfl)
      (all rfl rfl rfl rfl rfl rfl)
      (all rfl rfl rfl rfl rfl rfl)
      (all rfl rfl rfl rfl rfl rfl))

/-- The rank bound five fails when the kernel may be negative: a positive semidefinite kernel
satisfies all other comparison laws and factors through four coordinates. -/
theorem nonneg_necessary_for_rank : Exists (fun K : Perm → Perm → FiniteRatio =>
    And (SignedComparisonLaws op K) (And
      (∀ (n : Nat) (x : Nat → Perm) (c : Nat → FiniteRatio),
        FiniteRatio.Le FiniteRatio.zero (quadraticForm K n x c))
      (KernelRank.FactorsThrough (fun g h => (K g h).toRatio) Nat.zero.succ.succ.succ.succ))) :=
  Exists.intro fourKernel
    (And.intro fourKernel_laws (And.intro fourKernel_positive fourKernel_factorsThrough))

/-- The classification at rank five fails when the kernel may be negative: a positive
semidefinite kernel satisfies all other comparison laws, factors through five coordinates and is
not carried to the kernel of common values by any map. -/
theorem nonneg_necessary_for_classification : Exists (fun K : Perm → Perm → FiniteRatio =>
    And (SignedComparisonLaws op K) (And
      (∀ (n : Nat) (x : Nat → Perm) (c : Nat → FiniteRatio),
        FiniteRatio.Le FiniteRatio.zero (quadraticForm K n x c))
      (And (KernelRank.FactorsThrough (fun g h => (K g h).toRatio)
          Nat.zero.succ.succ.succ.succ.succ)
        (Not (Exists (fun φ : Perm → Perm =>
          ∀ g h, (K g h).Equivalent (kernel (φ g) (φ h)))))))) :=
  Exists.intro signedKernel (And.intro signedKernel_laws (And.intro signedKernel_positive
    (And.intro signedKernel_factorsThrough (fun hyp => hyp.elim (fun φ same =>
      negative_ne (agreements (φ id) (φ s)) (same id s))))))

end Omega.FiniteHeap.Perm

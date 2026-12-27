/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Combinatorics.FiniteHeap.Basic
public import OmegaMath.Data.FiniteRatio.Order

/-!
Omega original.

The symmetric group on three letters with the kernel that counts common values. It is a finite
comparison: a heap with a symmetric, nonnegative, positive semidefinite rational kernel that is
invariant under translations and equals one only on the diagonal.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteHeap

open KernelRank (Row)

/-- The quadratic form `∑ᵢ∑ⱼ cᵢ cⱼ K(xᵢ, xⱼ)` of a finite weighted sample. -/
def quadraticForm {X : Type} (K : X → X → FiniteRatio) (n : Nat) (x : Nat → X)
    (c : Nat → FiniteRatio) : FiniteRatio :=
  FactorRank.sum rationalRing (fun i => (c i).mul
    (FactorRank.sum rationalRing (fun j => (c j).mul (K (x i) (x j))) n)) n

/-- A heap with a rational kernel that is symmetric, equal to one exactly on the diagonal and
invariant under both translations, with a zero value and a noncommutative operation. The kernel
may take negative values. -/
structure SignedComparisonLaws {X : Type} (op : X → X → X → X) (K : X → X → FiniteRatio) :
    Prop where
  heap : (Heap.mk op : Heap X Eq).Laws
  symm : ∀ x y, (K x y).Equivalent (K y x)
  one_iff : ∀ x y, Iff ((K x y).Equivalent FiniteRatio.one) (Eq x y)
  right : ∀ x y u v, (K (op x u v) (op y u v)).Equivalent (K x y)
  left : ∀ x y u v, (K (op u v x) (op u v y)).Equivalent (K x y)
  zero_value : Exists (fun x => Exists (fun y => (K x y).Equivalent FiniteRatio.zero))
  noncommutative : Exists (fun x => Exists (fun y => Exists (fun z =>
    Not (Eq (op x y z) (op z y x)))))

/-- The comparison laws whose kernel takes no negative value. Positive semidefiniteness is not
part of these laws. -/
structure ComparisonLaws {X : Type} (op : X → X → X → X) (K : X → X → FiniteRatio) : Prop
    extends SignedComparisonLaws op K where
  nonneg : ∀ x y, FiniteRatio.Le FiniteRatio.zero (K x y)

/-- The comparison laws together with positive semidefiniteness on finite samples. -/
structure Comparison {X : Type} (op : X → X → X → X) (K : X → X → FiniteRatio) : Prop
    extends ComparisonLaws op K where
  positive : ∀ (n : Nat) (x : Nat → X) (c : Nat → FiniteRatio),
    FiniteRatio.Le FiniteRatio.zero (quadraticForm K n x c)

/-- A kernel that is a nonnegative multiple of a sum of products of features is positive
semidefinite. -/
theorem quadraticForm_nonneg {X : Type} (K : X → X → FiniteRatio) (w : FiniteRatio)
    (hw : FiniteRatio.Le FiniteRatio.zero w) (m : Nat) (F : X → Nat → FiniteRatio)
    (h : ∀ x y, (K x y).Equivalent
      (w.mul (FactorRank.sum rationalRing (fun k => (F x k).mul (F y k)) m)))
    (n : Nat) (x : Nat → X) (c : Nat → FiniteRatio) :
    FiniteRatio.Le FiniteRatio.zero (quadraticForm K n x c) :=
  let r := rationalRing
  let law := rationalRingLaws
  let Y := fun k => FactorRank.sum r (fun i => r.mul (c i) (F (x i) k)) n
  have collect : ∀ Z : Nat → FiniteRatio, r.eqv
      (FactorRank.sum r (fun i => r.mul (c i)
        (r.mul w (FactorRank.sum r (fun k => r.mul (F (x i) k) (Z k)) m))) n)
      (r.mul w (FactorRank.sum r (fun k => r.mul (Y k) (Z k)) m)) := fun Z =>
    law.trans (RangeRing.sum_congr r law _
      (fun i => r.mul w (FactorRank.sum r (fun k =>
        r.mul (r.mul (c i) (F (x i) k)) (Z k)) m))
      (fun i =>
        let s := FactorRank.sum r (fun k => r.mul (F (x i) k) (Z k)) m
        law.trans (Polynomial.prove r law (.cons (c i) (.cons w (.cons s (.nil r))))
          (Polynomial.e0.mul (Polynomial.e1.mul Polynomial.e2))
          (Polynomial.e1.mul (Polynomial.e0.mul Polynomial.e2)) rfl)
          (law.mul_congr (law.refl w) (law.trans
            (law.symm (RangeBilinear.sum_mul_left r law (c i)
              (fun k => r.mul (F (x i) k) (Z k)) m))
            (RangeRing.sum_congr r law _ _
              (fun k => law.symm (law.mul_assoc (c i) (F (x i) k) (Z k))) m)))) n)
      (law.trans (RangeBilinear.sum_mul_left r law w
          (fun i => FactorRank.sum r (fun k => r.mul (r.mul (c i) (F (x i) k)) (Z k)) m) n)
        (law.mul_congr (law.refl w) (law.trans
          (Matrix.CubicTrace.sum_swap r law (fun i k => r.mul (r.mul (c i) (F (x i) k)) (Z k)) n m)
          (RangeRing.sum_congr r law _ _ (fun k =>
            RangeRing.sum_mul_right r law (fun i => r.mul (c i) (F (x i) k)) (Z k) n) m))))
  have inner : ∀ i, r.eqv (FactorRank.sum r (fun j => r.mul (c j) (K (x i) (x j))) n)
      (r.mul w (FactorRank.sum r (fun k => r.mul (F (x i) k) (Y k)) m)) := fun i =>
    law.trans (RangeRing.sum_congr r law _
        (fun j => r.mul (c j)
          (r.mul w (FactorRank.sum r (fun k => r.mul (F (x j) k) (F (x i) k)) m)))
        (fun j => law.mul_congr (law.refl (c j)) (law.trans (h (x i) (x j))
          (law.mul_congr (law.refl w) (RangeRing.sum_congr r law _ _
            (fun k => law.mul_comm (F (x i) k) (F (x j) k)) m)))) n)
      (law.trans (collect (F (x i))) (law.mul_congr (law.refl w)
        (RangeRing.sum_congr r law _ _ (fun k => law.mul_comm (Y k) (F (x i) k)) m)))
  have whole : r.eqv (quadraticForm K n x c)
      (r.mul w (FactorRank.sum r (fun k => r.mul (Y k) (Y k)) m)) :=
    law.trans (RangeRing.sum_congr r law _ _
      (fun i => law.mul_congr (law.refl (c i)) (inner i)) n) (collect Y)
  have square_nonneg : ∀ a : FiniteRatio, FiniteRatio.Le FiniteRatio.zero (a.mul a) := fun a =>
    (FiniteRatio.le_total FiniteRatio.zero a).elim (fun g => FiniteRatio.mul_nonneg g g)
      (fun g => FiniteRatio.le_trans
        (FiniteRatio.mul_nonneg (FiniteRatio.neg_nonneg g) (FiniteRatio.neg_nonneg g))
        (FiniteRatio.le_of_equivalent (Polynomial.prove r law (.cons a (.nil r))
          (Polynomial.e0.neg.mul Polynomial.e0.neg) (Polynomial.e0.mul Polynomial.e0) rfl)))
  have squares : FiniteRatio.Le FiniteRatio.zero
      (FactorRank.sum r (fun k => r.mul (Y k) (Y k)) m) :=
    Nat.rec (motive := fun m => FiniteRatio.Le FiniteRatio.zero
        (FactorRank.sum r (fun k => r.mul (Y k) (Y k)) m))
      (FiniteRatio.le_refl FiniteRatio.zero)
      (fun k ih => FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent
          (law.add_zero FiniteRatio.zero))
        (FiniteRatio.add_le_add ih (square_nonneg (Y k)))) m
  FiniteRatio.le_trans (FiniteRatio.mul_nonneg hw squares) (FiniteRatio.ge_of_equivalent whole)

/-- The six permutations of three letters, written in the transpositions `s` and `t` of
neighbouring letters. -/
inductive Perm where
  | id
  | s
  | t
  | st
  | ts
  | sts

namespace Perm

/-- A family over the six permutations from its six members. -/
theorem all {P : Perm → Prop} (h0 : P id) (h1 : P s) (h2 : P t) (h3 : P st) (h4 : P ts)
    (h5 : P sts) (g : Perm) : P g :=
  Perm.rec (motive := P) h0 h1 h2 h3 h4 h5 g

/-- The image of a letter `0`, `1` or `2`. -/
def apply (g : Perm) : Nat → Nat :=
  let a := Nat.zero
  let b := a.succ
  let c := b.succ
  let images := fun x y z : Nat => (Row.cons x (.cons y (.cons z .nil))).get Nat.zero
  Perm.rec (motive := fun _ => Nat → Nat) (images a b c) (images b a c) (images a c b)
    (images b c a) (images c a b) (images c b a) g

/-- Composition of permutations; the right factor acts first. -/
def mul (g h : Perm) : Perm :=
  Perm.rec (motive := fun _ => Perm → Perm)
    (Perm.rec (motive := fun _ => Perm) .id .s .t .st .ts .sts)
    (Perm.rec (motive := fun _ => Perm) .s .id .st .t .sts .ts)
    (Perm.rec (motive := fun _ => Perm) .t .ts .id .sts .s .st)
    (Perm.rec (motive := fun _ => Perm) .st .sts .s .ts .id .t)
    (Perm.rec (motive := fun _ => Perm) .ts .t .sts .id .st .s)
    (Perm.rec (motive := fun _ => Perm) .sts .st .ts .s .t .id) g h

/-- The inverse permutation. -/
def inv (g : Perm) : Perm :=
  Perm.rec (motive := fun _ => Perm) .id .s .t .ts .st .sts g

/-- The number of a permutation in the order of the constructors. -/
def code (g : Perm) : Nat :=
  let one := Nat.zero.succ
  Perm.rec (motive := fun _ => Nat) Nat.zero one one.succ one.succ.succ one.succ.succ.succ
    one.succ.succ.succ.succ g

/-- The permutation with a given number. -/
def decode (i : Nat) : Perm :=
  (Row.cons Perm.id (.cons .s (.cons .t (.cons .st (.cons .ts (.cons .sts .nil)))))).get .id i

theorem decode_code : ∀ g : Perm, Eq (decode g.code) g := all rfl rfl rfl rfl rfl rfl

private def check (p : Perm → Bool) : Bool :=
  Bool.and (Bool.and (Bool.and (Bool.and (Bool.and (p id) (p s)) (p t)) (p st)) (p ts)) (p sts)

private theorem and_split (a b : Bool) : Eq (Bool.and a b) .true →
    And (Eq a .true) (Eq b .true) :=
  Bool.rec (motive := fun a => Eq (Bool.and a b) .true → And (Eq a .true) (Eq b .true))
    (fun e => And.intro e (Bool.rec (motive := fun b => Eq (Bool.and .false b) .true →
      Eq b .true) (fun e => e) (fun _ => rfl) b e))
    (fun e => And.intro rfl e) a

private theorem check_get {p : Perm → Bool} (h : Eq (check p) .true) (g : Perm) :
    Eq (p g) .true :=
  have h5 := and_split _ _ h
  have h4 := and_split _ _ h5.left
  have h3 := and_split _ _ h4.left
  have h2 := and_split _ _ h3.left
  have h1 := and_split _ _ h2.left
  all (P := fun g => Eq (p g) .true) h1.left h1.right h2.right h3.right h4.right h5.right g

private theorem natEq_true {i j : Nat} : Eq (Arithmetic.natEq i j) .true → Eq i j :=
  Arithmetic.natEq_cases i j (fun b => Eq b .true → Eq i j) (fun e _ => e)
    (fun _ e => False.elim (Bool.noConfusion e))

private theorem code_injective {g h : Perm} (e : Eq g.code h.code) : Eq g h :=
  (decode_code g).symm.trans ((congrArg decode e).trans (decode_code h))

/-- The six permutations with composition. -/
def ops : GroupOps Perm Eq := ⟨fun _ => id, mul, inv⟩

/-- The six permutations form a group. -/
theorem group : ops.Laws :=
  And.intro (And.intro (fun _ => rfl) (And.intro (fun _ _ e => e.symm)
      (fun _ _ _ e f => e.trans f)))
    (And.intro (fun _ _ _ _ e f => Eq.map₂ mul e f) (And.intro
      (fun a b c => code_injective (natEq_true (check_get (check_get (check_get
        (p := fun a => check (fun b => check (fun c =>
          Arithmetic.natEq (mul (mul a b) c).code (mul a (mul b c)).code))) rfl a) b) c)))
      (And.intro (all rfl rfl rfl rfl rfl rfl) (all rfl rfl rfl rfl rfl rfl))))

/-- The heap operation `g h⁻¹ k`. -/
def op (g h k : Perm) : Perm := mul (mul g (inv h)) k

/-- The number of letters with the same image under both permutations. -/
def agreements (g h : Perm) : Nat :=
  let same := fun i => Bool.rec (motive := fun _ => Nat) Nat.zero Nat.zero.succ
    (Arithmetic.natEq (apply g i) (apply h i))
  let one := Nat.zero.succ
  Nat.add (Nat.add (same Nat.zero) (same one)) (same one.succ)

/-- The third of the number of common values. -/
def kernel (g h : Perm) : FiniteRatio := ⟨Int.ofNat (agreements g h), Nat.zero.succ.succ⟩

private theorem kernel_congr {g h g' h' : Perm} (e : Eq (agreements g h) (agreements g' h')) :
    (kernel g h).Equivalent (kernel g' h') :=
  Eq.subst (motive := fun n : Nat =>
      (kernel g h).Equivalent ⟨Int.ofNat n, Nat.zero.succ.succ⟩) e
    (FiniteRatio.equivalent_refl (kernel g h))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem mul_checked : Eq (check (fun g => check (fun h => Bool.and
    (Bool.and (Arithmetic.natEq (apply (mul g h) Nat.zero) (apply g (apply h Nat.zero)))
      (Arithmetic.natEq (apply (mul g h) Nat.zero.succ) (apply g (apply h Nat.zero.succ))))
    (Arithmetic.natEq (apply (mul g h) Nat.zero.succ.succ)
      (apply g (apply h Nat.zero.succ.succ)))))) .true := rfl

/-- The multiplication table is composition of maps. -/
theorem apply_mul (g h : Perm) (i : Nat) (hi : Nat.lt i Nat.zero.succ.succ.succ) :
    Eq (apply (mul g h) i) (apply g (apply h i)) :=
  have e := and_split _ _ (check_get (check_get mul_checked g) h)
  have e' := and_split _ _ e.left
  KernelRank.AllBelow.get (P := fun i => Eq (apply (mul g h) i) (apply g (apply h i)))
    (n := Nat.zero.succ.succ.succ) (And.intro (And.intro (And.intro True.intro
      (natEq_true e'.left)) (natEq_true e'.right)) (natEq_true e.right)) i hi

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The kernel is a third of the number of fixed letters of `g⁻¹ h`. -/
theorem agreements_eq_fixed (g h : Perm) : Eq (agreements g h) (agreements id (mul (inv g) h)) :=
  natEq_true (check_get (check_get (p := fun g => check (fun h =>
    Arithmetic.natEq (agreements g h) (agreements id (mul (inv g) h)))) rfl g) h)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The number of common values is symmetric. -/
theorem agreements_symm (g h : Perm) : Eq (agreements g h) (agreements h g) :=
  natEq_true (check_get (check_get (p := fun g => check (fun h =>
    Arithmetic.natEq (agreements g h) (agreements h g))) rfl g) h)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The number of common values does not change under a common left factor. -/
theorem agreements_left (a g h : Perm) :
    Eq (agreements (mul a g) (mul a h)) (agreements g h) :=
  natEq_true (check_get (check_get (check_get (p := fun a => check (fun g => check (fun h =>
    Arithmetic.natEq (agreements (mul a g) (mul a h)) (agreements g h)))) rfl a) g) h)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The number of common values does not change under a common right factor. -/
theorem agreements_right (a g h : Perm) :
    Eq (agreements (mul g a) (mul h a)) (agreements g h) :=
  natEq_true (check_get (check_get (check_get (p := fun a => check (fun g => check (fun h =>
    Arithmetic.natEq (agreements (mul g a) (mul h a)) (agreements g h)))) rfl a) g) h)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem three_iff_checked : Eq (check (fun g => check (fun h => Bool.beq
    (Arithmetic.natEq (agreements g h) Nat.zero.succ.succ.succ)
    (Arithmetic.natEq g.code h.code)))) .true := rfl

private theorem beq_true (a b : Bool) : Eq (Bool.beq a b) .true → Eq a b :=
  Bool.rec (motive := fun a => Eq (Bool.beq a b) .true → Eq a b)
    (Bool.rec (motive := fun b => Eq (Bool.beq .false b) .true → Eq .false b)
      (fun _ => rfl) (fun e => e) b)
    (Bool.rec (motive := fun b => Eq (Bool.beq .true b) .true → Eq .true b)
      (fun e => e.symm) (fun _ => rfl) b) a

private theorem natEq_self {i j : Nat} (h : Eq i j) : Eq (Arithmetic.natEq i j) .true :=
  Arithmetic.natEq_cases i j (fun b => Eq b .true) (fun _ => rfl) (fun e => False.elim (e h))

/-- Two permutations agree at all three letters only when they are equal. -/
theorem agreements_eq_three_iff (g h : Perm) :
    Iff (Eq (agreements g h) Nat.zero.succ.succ.succ) (Eq g h) :=
  have e := beq_true _ _ (check_get (check_get three_iff_checked g) h)
  Iff.intro (fun a => code_injective (natEq_true (e.symm.trans (natEq_self a))))
    (fun a => natEq_true (e.trans (natEq_self (congrArg code a))))

private theorem kernel_one_iff (g h : Perm) :
    Iff ((kernel g h).Equivalent FiniteRatio.one) (Eq g h) :=
  let n := agreements g h
  let three := Nat.zero.succ.succ.succ
  have left : Eq ((Int.ofNat n).mul Int.one) (Int.ofNat n) := Int.mul_one (Int.ofNat n)
  have right : Eq (Int.one.mul (Int.ofNat three)) (Int.ofNat three) :=
    Int.one_mul (Int.ofNat three)
  Iff.intro (fun e => (agreements_eq_three_iff g h).mp
      (congrArg Int.natAbs (left.symm.trans (Eq.trans e right))))
    (fun e => left.trans ((congrArg Int.ofNat ((agreements_eq_three_iff g h).mpr e)).trans
      right.symm))

/-- The nine entries of the permutation matrix. -/
def entries (g : Perm) : Nat → FiniteRatio :=
  let o := FiniteRatio.zero
  let e := FiniteRatio.one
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

private theorem third_nonneg :
    FiniteRatio.Le FiniteRatio.zero ⟨Int.one, Nat.zero.succ.succ⟩ :=
  FiniteRatio.zero_le_iff_num_nonneg.mpr (Int.NonNeg.mk Nat.zero.succ)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The kernel is a third of the trace pairing of permutation matrices. -/
theorem kernel_eq_trace : ∀ g h : Perm, (kernel g h).Equivalent
    (FiniteRatio.mul ⟨Int.one, Nat.zero.succ.succ⟩
      (FactorRank.sum rationalRing (fun k => (entries g k).mul (entries h k))
        Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ)) :=
  all
    (Perm.all rfl rfl rfl rfl rfl rfl)
    (Perm.all rfl rfl rfl rfl rfl rfl)
    (Perm.all rfl rfl rfl rfl rfl rfl)
    (Perm.all rfl rfl rfl rfl rfl rfl)
    (Perm.all rfl rfl rfl rfl rfl rfl)
    (Perm.all rfl rfl rfl rfl rfl rfl)

/-- The six permutations with the kernel of common values form a comparison. -/
theorem comparison : Comparison op kernel where
  heap := group.heap_laws
  symm g h := kernel_congr (agreements_symm g h)
  one_iff := kernel_one_iff
  nonneg g h := FiniteRatio.zero_le_iff_num_nonneg.mpr (Int.NonNeg.mk (agreements g h))
  right g h u v := kernel_congr ((agreements_right v (mul g (inv u)) (mul h (inv u))).trans
    (agreements_right (inv u) g h))
  left g h u v := kernel_congr (agreements_left (mul u (inv v)) g h)
  positive := quadraticForm_nonneg kernel ⟨Int.one, Nat.zero.succ.succ⟩ third_nonneg _ entries
    kernel_eq_trace
  zero_value := Exists.intro id (Exists.intro st
    (FiniteRatio.equivalent_zero_iff_num_eq_zero.mpr rfl))
  noncommutative := Exists.intro s (Exists.intro id (Exists.intro t
    (fun e => Nat.succ_ne_zero _ (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj
      (congrArg code e.symm)))))))

/-- The six permutations are numbered by the numbers below six. -/
def enumeration : Enumeration Perm Nat.zero.succ.succ.succ.succ.succ.succ where
  point := decode
  index := code
  index_lt := all
    (Nat.zero_lt_succ _)
    (Nat.succ_le_succ (Nat.zero_lt_succ _))
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_lt_succ _)))
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_lt_succ _))))
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_lt_succ _)))))
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.zero_lt_succ _))))))
  point_index := decode_code
  index_point := KernelRank.AllBelow.get (And.intro (And.intro (And.intro (And.intro (And.intro
    (And.intro True.intro rfl) rfl) rfl) rfl) rfl) rfl)

/-- The coordinates of a permutation matrix in the basis `1, s, t, st, ts`. -/
def coordinates (g : Perm) : Nat → Int :=
  let o := Int.zero
  let e := Int.one
  let row := fun a b c d f : Int =>
    (Row.cons a (.cons b (.cons c (.cons d (.cons f .nil))))).get Int.zero
  Perm.rec (motive := fun _ => Nat → Int) (row e o o o o) (row o e o o o) (row o o e o o)
    (row o o o e o) (row o o o o e) (row e e.neg e.neg e e) g

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The kernel factors through five rational coordinates. -/
theorem factorsThrough_five : KernelRank.FactorsThrough
    (fun g h => (kernel g h).toRatio) Nat.zero.succ.succ.succ.succ.succ :=
  KernelRank.factorsThrough_of_integer _ coordinates
    (fun h k => Int.ofNat (agreements (decode k) h)) (fun _ => Nat.zero)
    (fun _ => Nat.zero.succ.succ) _
    (all
    (Perm.all rfl rfl rfl rfl rfl rfl)
    (Perm.all rfl rfl rfl rfl rfl rfl)
    (Perm.all rfl rfl rfl rfl rfl rfl)
    (Perm.all rfl rfl rfl rfl rfl rfl)
    (Perm.all rfl rfl rfl rfl rfl rfl)
    (Perm.all rfl rfl rfl rfl rfl rfl))

end Perm

end Omega.FiniteHeap

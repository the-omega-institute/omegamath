/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Matrix.FactorRank
public import OmegaMath.Data.IntRatio
import OmegaMath.Data.FiniteRatio.Order

/-!
Omega original.

The least number of rational coordinates through which a rational kernel factors. An integer
matrix with an integer inverse up to a scalar certifies the lower bound, and an integer
bilinear formula over a common denominator gives the upper bound.
-/

noncomputable section

@[expose] public section

namespace Omega.KernelRank

open Arithmetic (natEq natEq_cases)

/-- A finite list of entries. -/
inductive Row (X : Type) where
  | nil
  | cons (head : X) (tail : Row X)

/-- The entry at a position, or a default value beyond the end. -/
def Row.get {X : Type} (default : X) (xs : Row X) : Nat → X :=
  Row.rec (motive := fun _ => Nat → X) (fun _ => default)
    (fun head _ ih k => Nat.rec (motive := fun _ => X) head (fun k _ => ih k) k) xs

def Row.length {X : Type} (xs : Row X) : Nat :=
  Row.rec (motive := fun _ => Nat) Nat.zero (fun _ _ n => n.succ) xs

/-- Beyond the end a list returns the default value. -/
theorem Row.get_default {X : Type} (default : X) (xs : Row X) :
    ∀ k : Nat, Nat.le xs.length k → Eq (xs.get default k) default :=
  Row.rec (motive := fun xs => ∀ k : Nat, Nat.le (Row.length xs) k →
      Eq (Row.get default xs k) default)
    (fun _ _ => rfl)
    (fun _ tail ih k => Nat.rec (motive := fun k => Nat.le (Row.length tail).succ k →
        Eq (Row.get default (Row.cons _ tail) k) default)
      (fun h => False.elim (Nat.not_succ_le_zero _ h))
      (fun k _ h => ih k (Nat.le_of_succ_le_succ h)) k) xs

/-- The entry of a table of integers, or zero outside the table. -/
def entry (rows : Row (Row Int)) (i j : Nat) : Int := (rows.get .nil i).get Int.zero j

/-- The conjunction of a predicate over all indices below a bound. -/
def AllBelow (P : Nat → Prop) (n : Nat) : Prop :=
  Nat.rec (motive := fun _ => Prop) True (fun k ih => And ih (P k)) n

theorem AllBelow.get {P : Nat → Prop} {n : Nat} (h : AllBelow P n) :
    ∀ i, Nat.lt i n → P i :=
  (Nat.rec (motive := fun n => AllBelow P n → ∀ i, Nat.lt i n → P i)
    (fun _ i hi => False.elim (Nat.not_succ_le_zero i hi))
    (fun n ih h i hi => natEq_cases i n (fun _ => P i)
      (fun e => Eq.subst (motive := P) e.symm h.right)
      (fun hne => ih h.left i (Arithmetic.lt_of_le_of_ne (Nat.le_of_succ_le_succ hi) hne))) n) h

/-- The rational kernel `K` factors through `m` coordinates. -/
def FactorsThrough {X : Type} (K : X → X → IntRatio) (m : Nat) : Prop :=
  Exists (fun f : X → Nat → FiniteRatio => Exists (fun g : X → Nat → FiniteRatio =>
    ∀ p q : X, IntRatio.Equivalent (K p q)
      (FactorRank.sum rationalRing (fun k => rationalRing.mul (f p k) (g q k)) m).toRatio))

/-- Zero is recognizable among rational numbers, and there are no zero divisors. -/
theorem rational_domain : FactorRank.Domain rationalRing where
  decide_zero a := (Int.eq_zero_or_ne_zero a.num).elim
    (fun h => Or.inl (FiniteRatio.equivalent_zero_iff_num_eq_zero.mpr h))
    (fun h => Or.inr (fun e => h (FiniteRatio.equivalent_zero_iff_num_eq_zero.mp e)))
  no_zero_divisors _ _ h := FiniteRatio.mul_eq_zero_iff.mp h
  one_ne_zero h := Int.ofNat_succ_ne_zero Nat.zero
    (FiniteRatio.equivalent_zero_iff_num_eq_zero.mp h)

private theorem ratio_of_eq {x y : IntRatio} (h : Eq x y) : IntRatio.Equivalent x y :=
  Eq.subst (motive := IntRatio.Equivalent x) h (IntRatio.equivalent_refl x)

/-- A sum of products over common denominators is the integer sum over their product. -/
theorem sum_common_denominator (a b : Nat → Int) (c d m : Nat) :
    IntRatio.Equivalent
      (FactorRank.sum rationalRing
        (fun k => rationalRing.mul ⟨a k, c⟩ ⟨b k, d⟩) m).toRatio
      (IntRatio.value (sumRange Int.zero Int.add (fun k => (a k).mul (b k)) m)
        (c.succ.mul d.succ)) :=
  let n := c.succ.mul d.succ
  Nat.rec (motive := fun m => IntRatio.Equivalent
      (FactorRank.sum rationalRing
        (fun k => rationalRing.mul ⟨a k, c⟩ ⟨b k, d⟩) m).toRatio
      (IntRatio.value (sumRange Int.zero Int.add (fun k => (a k).mul (b k)) m) n))
    (IntRatio.value_zero n (fun h => (Nat.mul_eq_zero.mp h).elim (Nat.succ_ne_zero c)
      (Nat.succ_ne_zero d))).symm
    (fun k ih => (IntRatio.add_congr ih
        (ratio_of_eq (IntRatio.value_mul (a k) (b k) c.succ d.succ))).trans
      (IntRatio.value_add_same _ ((a k).mul (b k)) n)) m

/-- Integer coordinates over positive denominators give a rational factorization. -/
theorem factorsThrough_of_integer {X : Type} (K : X → X → IntRatio) (a b : X → Nat → Int)
    (c d : X → Nat) (m : Nat)
    (h : ∀ p q : X, IntRatio.Equivalent (K p q)
      (IntRatio.value (sumRange Int.zero Int.add (fun k => (a p k).mul (b q k)) m)
        ((c p).succ.mul (d q).succ))) : FactorsThrough K m :=
  Exists.intro (fun p k => ⟨a p k, c p⟩) (Exists.intro (fun q k => ⟨b q k, d q⟩)
    (fun p q => (h p q).trans (sum_common_denominator (a p) (b q) (c p) (d q) m).symm))

/-- The strict order of natural numbers as a Boolean. -/
def below (k n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun n => Nat.rec Bool.false (fun _ _ => Bool.true) n)
    (fun _ ih n => Nat.rec Bool.false (fun n _ => ih n) n) k n

theorem below_of_lt (k : Nat) : ∀ n : Nat, Nat.lt k n → Eq (below k n) Bool.true :=
  Nat.rec (motive := fun k => ∀ n : Nat, Nat.lt k n → Eq (below k n) Bool.true)
    (fun n => Nat.rec (motive := fun n => Nat.lt Nat.zero n → Eq (below Nat.zero n) Bool.true)
      (fun h => False.elim (Nat.not_succ_le_zero Nat.zero h)) (fun _ _ _ => rfl) n)
    (fun k ih n => Nat.rec (motive := fun n => Nat.lt k.succ n → Eq (below k.succ n) Bool.true)
      (fun h => False.elim (Nat.not_succ_le_zero k.succ h))
      (fun n _ h => ih n (Nat.le_of_succ_le_succ h)) n) k

theorem below_of_le (k : Nat) : ∀ n : Nat, Nat.le n k → Eq (below k n) Bool.false :=
  Nat.rec (motive := fun k => ∀ n : Nat, Nat.le n k → Eq (below k n) Bool.false)
    (fun n => Nat.rec (motive := fun n => Nat.le n Nat.zero → Eq (below Nat.zero n) Bool.false)
      (fun _ => rfl) (fun n _ h => False.elim (Nat.not_succ_le_zero n h)) n)
    (fun k ih n => Nat.rec (motive := fun n => Nat.le n k.succ → Eq (below k.succ n) Bool.false)
      (fun _ => rfl) (fun n _ h => ih n (Nat.le_of_succ_le_succ h)) n) k

/-- The first `n` terms of a sequence, continued by zero. -/
def truncate (f : Nat → FiniteRatio) (n k : Nat) : FiniteRatio :=
  Bool.rec (motive := fun _ => FiniteRatio) FiniteRatio.zero (f k) (below k n)

private theorem sum_truncate (f g : Nat → FiniteRatio) (n m : Nat) (h : Nat.le n m) :
    rationalRing.eqv (FactorRank.sum rationalRing (fun k => rationalRing.mul (f k) (g k)) n)
      (FactorRank.sum rationalRing (fun k => rationalRing.mul (truncate f n k) (g k)) m) :=
  let law := rationalRingLaws
  let F := fun k => rationalRing.mul (truncate f n k) (g k)
  law.trans
    (FactorRank.sum_congr_lt law _ F n (fun k hk => law.mul_congr
      (Eq.subst (motive := fun b : Bool => rationalRing.eqv (f k)
          (Bool.rec (motive := fun _ => FiniteRatio) FiniteRatio.zero (f k) b))
        (below_of_lt k n hk).symm (law.refl (f k))) (law.refl (g k))))
    (Nat.rec (motive := fun m => Nat.le n m → rationalRing.eqv
        (FactorRank.sum rationalRing F n) (FactorRank.sum rationalRing F m))
      (fun h => Eq.subst (motive := fun t : Nat => rationalRing.eqv
          (FactorRank.sum rationalRing F n) (FactorRank.sum rationalRing F t))
        (Nat.le_antisymm h (Nat.zero_le n)) (law.refl _))
      (fun m ih h => natEq_cases n m.succ (fun _ => rationalRing.eqv
          (FactorRank.sum rationalRing F n) (FactorRank.sum rationalRing F m.succ))
        (fun e => Eq.subst (motive := fun t : Nat => rationalRing.eqv
            (FactorRank.sum rationalRing F n) (FactorRank.sum rationalRing F t))
          e (law.refl _))
        (fun hne =>
          have small : Nat.le n m := Nat.le_of_succ_le_succ (Arithmetic.lt_of_le_of_ne h hne)
          have last : rationalRing.eqv (F m) rationalRing.zero :=
            law.trans (law.mul_congr (Eq.subst (motive := fun b : Bool => rationalRing.eqv
                (Bool.rec (motive := fun _ => FiniteRatio) FiniteRatio.zero (f m) b)
                FiniteRatio.zero)
              (below_of_le m n small).symm (law.refl FiniteRatio.zero)) (law.refl (g m)))
              (law.zero_mul (g m))
          law.trans (ih small) (law.symm (law.trans
            (law.add_congr (law.refl (FactorRank.sum rationalRing F m)) last)
            (law.add_zero _))))) m h)

/-- A kernel that factors through `n` coordinates factors through any larger number. -/
theorem FactorsThrough.mono {X : Type} {K : X → X → IntRatio} {n m : Nat}
    (h : FactorsThrough K n) (hm : Nat.le n m) : FactorsThrough K m :=
  h.elim (fun f t => t.elim (fun g e =>
    Exists.intro (fun p => truncate (f p) n) (Exists.intro g (fun p q =>
      (e p q).trans (sum_truncate (f p) (g q) n m hm)))))

private theorem clear_denominator (t : Int) (a b : Nat) (ha : Not (Eq a Nat.zero))
    (hb : Not (Eq b Nat.zero)) (s : FiniteRatio)
    (h : IntRatio.Equivalent (IntRatio.value t (a.mul b)) s.toRatio) :
    FiniteRatio.Equivalent (FiniteRatio.ofInt t)
      (((FiniteRatio.ofInt (Int.ofNat a)).mul (FiniteRatio.ofInt (Int.ofNat b))).mul s) :=
  let n := a.mul b
  let one := Nat.zero.succ
  have hn : Not (Eq n Nat.zero) := fun e => (Nat.mul_eq_zero.mp e).elim ha hb
  have h1 : Not (Eq (one.mul one) Nat.zero) := fun e =>
    (Nat.mul_eq_zero.mp e).elim (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
  have factor := ratio_of_eq (IntRatio.value_mul (Int.ofNat a) (Int.ofNat b) one one)
  have product := (IntRatio.mul_congr factor
    (IntRatio.equivalent_refl (IntRatio.value t n))).trans
      (ratio_of_eq (IntRatio.value_mul (Int.ofNat n) t (one.mul one) n))
  have reduce : IntRatio.Equivalent (IntRatio.value t one)
      (IntRatio.value ((Int.ofNat n).mul t) ((one.mul one).mul n)) :=
    (IntRatio.value_cross_iff _ _ _ _ (Nat.succ_ne_zero _)
      (fun e => (Nat.mul_eq_zero.mp e).elim h1 hn)).mpr
        ((congrArg (fun k : Nat => t.mul (Int.ofNat k)) (Nat.one_mul n)).trans
          ((Int.mul_comm t (Int.ofNat n)).trans (Int.mul_one ((Int.ofNat n).mul t)).symm))
  reduce.trans (product.symm.trans (IntRatio.mul_congr
    (IntRatio.equivalent_refl
      ((FiniteRatio.ofInt (Int.ofNat a)).mul (FiniteRatio.ofInt (Int.ofNat b))).toRatio) h))

private theorem lift_sum (a b : Nat → Int) (n : Nat) (t : Int)
    (h : Eq (sumRange Int.zero Int.add (fun k => (a k).mul (b k)) n) t) :
    rationalRing.eqv (FactorRank.sum rationalRing (fun k => rationalRing.mul
      (FiniteRatio.ofInt (a k)) (FiniteRatio.ofInt (b k))) n) (FiniteRatio.ofInt t) :=
  (sum_common_denominator a b Nat.zero Nat.zero n).trans (ratio_of_eq
    (congrArg (fun s : Int => IntRatio.value s (Nat.zero.succ.mul Nat.zero.succ)) h))

/-- If the values of `K` at `n` points are `t i j / (N i · M j)` and the integer matrix `t` has
the integer inverse `H / δ` with `δ` nonzero, then `K` factors through `m` coordinates only when
`n ≤ m`. -/
theorem le_of_factorsThrough {X : Type} (K : X → X → IntRatio) (point : Nat → X)
    (N M : Nat → Nat) (hN : ∀ i, Not (Eq (N i) Nat.zero)) (hM : ∀ i, Not (Eq (M i) Nat.zero))
    (t H : Nat → Nat → Int) (δ : Int) (hδ : Not (Eq δ Int.zero)) (n m : Nat)
    (values : ∀ i j, Nat.lt i n → Nat.lt j n → IntRatio.Equivalent (K (point i) (point j))
      (IntRatio.value (t i j) ((N i).mul (M j))))
    (inverse : ∀ i k, Nat.lt i n → Nat.lt k n →
      Eq (sumRange Int.zero Int.add (fun j => (t i j).mul (H j k)) n)
        (Bool.rec (motive := fun _ => Int) Int.zero δ (natEq i k)))
    (h : FactorsThrough K m) : Nat.le n m :=
  let law := rationalRingLaws
  let r := rationalRing
  let cast := FiniteRatio.ofInt
  h.elim (fun f s => s.elim (fun g e =>
    FactorRank.le_of_factorization law rational_domain n m
      (fun i k => r.mul (cast (Int.ofNat (N i))) (f (point i) k))
      (fun j k => r.mul (cast (Int.ofNat (M j))) (g (point j) k))
      (fun i j => cast (t i j)) (fun j k => cast (H j k)) (cast δ)
      (fun z => hδ (FiniteRatio.equivalent_zero_iff_num_eq_zero.mp z))
      (fun k hk => lift_sum (t k) (fun j => H j k) n δ ((inverse k k hk hk).trans
        (natEq_cases k k (fun b => Eq (Bool.rec (motive := fun _ => Int) Int.zero δ b) δ)
          (fun _ => rfl) (fun hne => False.elim (hne rfl)))))
      (fun i k hi hk hne => lift_sum (t i) (fun j => H j k) n Int.zero ((inverse i k hi hk).trans
        (natEq_cases i k (fun b => Eq (Bool.rec (motive := fun _ => Int) Int.zero δ b) Int.zero)
          (fun h => False.elim (hne h)) (fun _ => rfl))))
      (fun i j hi hj =>
        let a := cast (Int.ofNat (N i))
        let b := cast (Int.ofNat (M j))
        let S := FactorRank.sum r (fun k => r.mul (f (point i) k) (g (point j) k)) m
        law.trans (clear_denominator (t i j) (N i) (M j) (hN i) (hM j) S
            ((values i j hi hj).symm.trans (e (point i) (point j))))
          (law.trans (law.symm (RangeBilinear.sum_mul_left r law (r.mul a b)
              (fun k => r.mul (f (point i) k) (g (point j) k)) m))
            (RangeRing.sum_congr r law _ _
              (fun k => Polynomial.prove r law (.cons a (.cons b (.cons (f (point i) k)
                (.cons (g (point j) k) (Polynomial.Variables.nil r)))))
                ((Polynomial.e0.mul Polynomial.e1).mul (Polynomial.e2.mul Polynomial.e3))
                ((Polynomial.e0.mul Polynomial.e2).mul (Polynomial.e1.mul Polynomial.e3)) rfl)
              m)))))

end Omega.KernelRank

/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Matrix.RationalKernelRank
public import OmegaMath.Ternion.Heap.Spinor

/-!
Omega original.

The exact rational ranks of the two fidelity kernels of quaternions. The projective kernel on
nonzero integer quaternions factors through ten rational coordinates and no fewer. The signed
kernel on rational unit quaternions factors through five and no fewer.
-/

noncomputable section

@[expose] public section

namespace Omega.KernelRank

open Quaternion Ternion

private theorem product_ne_zero {a b : Nat} (ha : Not (Eq a Nat.zero))
    (hb : Not (Eq b Nat.zero)) : Not (Eq (a.mul b) Nat.zero) :=
  fun h => (Nat.mul_eq_zero.mp h).elim ha hb

/-- The number of rays in the certificate of the projective kernel. -/
abbrev ten : Nat := Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ

/-- The number of spinors in the certificate of the signed kernel. -/
abbrev five : Nat := Nat.zero.succ.succ.succ.succ.succ

private theorem below_ten {P : Nat → Prop}
    (h0 : P Nat.zero)
    (h1 : P (Nat.zero.succ))
    (h2 : P (Nat.zero.succ.succ))
    (h3 : P (Nat.zero.succ.succ.succ))
    (h4 : P (Nat.zero.succ.succ.succ.succ))
    (h5 : P (Nat.zero.succ.succ.succ.succ.succ))
    (h6 : P (Nat.zero.succ.succ.succ.succ.succ.succ))
    (h7 : P (Nat.zero.succ.succ.succ.succ.succ.succ.succ))
    (h8 : P (Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ))
    (h9 : P (Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ)) : AllBelow P ten :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    (And.intro (And.intro True.intro h0) h1) h2) h3) h4) h5) h6) h7) h8) h9)

private theorem below_five {P : Nat → Prop}
    (h0 : P Nat.zero)
    (h1 : P (Nat.zero.succ))
    (h2 : P (Nat.zero.succ.succ))
    (h3 : P (Nat.zero.succ.succ.succ))
    (h4 : P (Nat.zero.succ.succ.succ.succ)) : AllBelow P five :=
  (And.intro (And.intro (And.intro (And.intro (And.intro True.intro h0) h1) h2) h3) h4)

/-! ### The projective kernel -/

/-- The ten rays `eᵢ` and `eᵢ + eⱼ` for `i < j`. -/
def tenRays : Row Quaternion :=
  .cons ⟨Int.one, Int.zero, Int.zero, Int.zero⟩
  (.cons ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
  (.cons ⟨Int.zero, Int.zero, Int.one, Int.zero⟩
  (.cons ⟨Int.zero, Int.zero, Int.zero, Int.one⟩
  (.cons ⟨Int.one, Int.one, Int.zero, Int.zero⟩
  (.cons ⟨Int.one, Int.zero, Int.one, Int.zero⟩
  (.cons ⟨Int.one, Int.zero, Int.zero, Int.one⟩
  (.cons ⟨Int.zero, Int.one, Int.one, Int.zero⟩
  (.cons ⟨Int.zero, Int.one, Int.zero, Int.one⟩
  (.cons ⟨Int.zero, Int.zero, Int.one, Int.one⟩ .nil)))))))))

/-- The ray at an index, or `1` beyond the end of the list. -/
def ray (i : Nat) : Quaternion := tenRays.get Quaternion.one i

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem ray_norms : AllBelow (fun i => Eq (ray i).normSq
    ((ray i).normSq.pred.succ)) ten :=
  below_ten rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- A list of ten integers. -/
def rowTen (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Int) : Row Int :=
  .cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 (.cons a6
  (.cons a7 (.cons a8 (.cons a9 .nil)))))))))

/-- Twice the inverse of the matrix of squared inner products of the ten rays. -/
def tenInverse : Row (Row Int) :=
  let o := Int.zero
  let f := Int.ofNat five
  let e := Int.one
  let n := Int.one.neg
  .cons (rowTen f e e e n n n o o o)
  (.cons (rowTen e f e e n o o n n o)
  (.cons (rowTen e e f e o n o n o n)
  (.cons (rowTen e e e f o o n o n n)
  (.cons (rowTen n n o o e o o o o o)
  (.cons (rowTen n o n o o e o o o o)
  (.cons (rowTen n o o n o o e o o o)
  (.cons (rowTen o n n o o o o e o o)
  (.cons (rowTen o n o n o o o o e o)
  (.cons (rowTen o o n n o o o o o e)
  (.nil))))))))))

/-- The squared inner product of two rays of the list. -/
def tenGram (i j : Nat) : Int := Int.square ((ray i).dot (ray j))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem ten_inverse : AllBelow (fun i => AllBelow (fun k =>
    Eq (sumRange Int.zero Int.add (fun j => (tenGram i j).mul (entry tenInverse j k)) ten)
      (Bool.rec (motive := fun _ => Int) Int.zero Int.two (Arithmetic.natEq i k)))
    ten) ten :=
  below_ten
    (below_ten rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (below_ten rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (below_ten rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (below_ten rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (below_ten rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (below_ten rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (below_ten rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (below_ten rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (below_ten rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (below_ten rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

/-- The ten monomials of degree two in the coordinates. -/
def monomials (q : Quaternion) : Row Int :=
  .cons (q.w.mul q.w) (.cons (q.x.mul q.x) (.cons (q.y.mul q.y) (.cons (q.z.mul q.z)
  (.cons (q.w.mul q.x) (.cons (q.w.mul q.y) (.cons (q.w.mul q.z)
  (.cons (q.x.mul q.y) (.cons (q.x.mul q.z) (.cons (q.y.mul q.z) .nil)))))))))

/-- The ten monomials with weight two on the mixed ones. -/
def weightedMonomials (q : Quaternion) : Row Int :=
  .cons (q.w.mul q.w) (.cons (q.x.mul q.x) (.cons (q.y.mul q.y) (.cons (q.z.mul q.z)
  (.cons (Int.two.mul (q.w.mul q.x)) (.cons (Int.two.mul (q.w.mul q.y))
  (.cons (Int.two.mul (q.w.mul q.z)) (.cons (Int.two.mul (q.x.mul q.y))
  (.cons (Int.two.mul (q.x.mul q.z)) (.cons (Int.two.mul (q.y.mul q.z)) .nil)))))))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The squared inner product is the weighted sum of the ten products of monomials. -/
theorem square_dot_eq_sum (p q : Quaternion) :
    Eq (Int.square (p.dot q)) (sumRange Int.zero Int.add
      (fun k => ((monomials p).get Int.zero k).mul ((weightedMonomials q).get Int.zero k))
      ten) :=
  let P := Quaternion.Polynomial.Coordinates.variables Nat.zero
  let Q := Quaternion.Polynomial.Coordinates.variables Nat.zero.succ.succ.succ.succ
  let T := Quaternion.Polynomial.Expr.one.double
  (P.dot Q).sq.sound
    ((((((((((Quaternion.Polynomial.Expr.zero.add
      ((P.w.mul P.w).mul (Q.w.mul Q.w))).add
      ((P.x.mul P.x).mul (Q.x.mul Q.x))).add
      ((P.y.mul P.y).mul (Q.y.mul Q.y))).add
      ((P.z.mul P.z).mul (Q.z.mul Q.z))).add
      ((P.w.mul P.x).mul (T.mul (Q.w.mul Q.x)))).add
      ((P.w.mul P.y).mul (T.mul (Q.w.mul Q.y)))).add
      ((P.w.mul P.z).mul (T.mul (Q.w.mul Q.z)))).add
      ((P.x.mul P.y).mul (T.mul (Q.x.mul Q.y)))).add
      ((P.x.mul P.z).mul (T.mul (Q.x.mul Q.z)))).add
      ((P.y.mul P.z).mul (T.mul (Q.y.mul Q.z))))
    (.cons p.w (.cons p.x (.cons p.y (.cons p.z
      (.cons q.w (.cons q.x (.cons q.y (.cons q.z .nil)))))))) rfl

private theorem succ_pred {n : Nat} (h : Not (Eq n Nat.zero)) : Eq n.pred.succ n :=
  (Nat.rec (motive := fun n => Not (Eq n Nat.zero) → Eq n.pred.succ n)
    (fun h => False.elim (h rfl)) (fun _ _ _ => rfl) n) h

private theorem norm_ne_zero (p : ProjTernion) : Not (Eq p.rep.normSq Nat.zero) :=
  normSq_ne_zero p.nonzero

/-- The projective kernel factors through the ten degree-two monomials divided by the squared
norm. -/
theorem projective_factorsThrough_ten :
    FactorsThrough ProjTernion.kappa ten :=
  factorsThrough_of_integer ProjTernion.kappa
    (fun p => (monomials p.rep).get Int.zero) (fun q => (weightedMonomials q.rep).get Int.zero)
    (fun p => p.rep.normSq.pred) (fun q => q.rep.normSq.pred) ten
    (fun p q => Eq.subst (motive := IntRatio.Equivalent (ProjTernion.kappa p q))
      (Eq.map₂ IntRatio.value (square_dot_eq_sum p.rep q.rep)
        (Eq.map₂ Nat.mul (succ_pred (norm_ne_zero p)) (succ_pred (norm_ne_zero q))).symm)
      (IntRatio.equivalent_refl (ProjTernion.kappa p q)))

private theorem ray_nonzero (i : Nat) : (ray i).Nonzero :=
  (Arithmetic.le_or_lt ten i).elim
    (fun h => Eq.subst (motive := Quaternion.Nonzero)
      (Row.get_default Quaternion.one tenRays i h).symm
      (fun e => int_one_ne_zero e.left))
    (fun h => nonzero_of_normSq_ne_zero
      (fun e => Nat.succ_ne_zero _ ((ray_norms.get i h).symm.trans e)))

/-- The projective kernel factors through `m` rational coordinates exactly when `10 ≤ m`: its
rank is ten. -/
theorem projective_factorsThrough_iff (m : Nat) :
    Iff (FactorsThrough ProjTernion.kappa m) (Nat.le ten m) :=
  let N := fun i => (ray i).normSq
  have hN : ∀ i, Not (Eq (N i) Nat.zero) := fun i => normSq_ne_zero (ray_nonzero i)
  Iff.intro
    (le_of_factorsThrough ProjTernion.kappa
      (fun i => ProjTernion.ofNonzero (ray i) (ray_nonzero i)) N N hN hN tenGram
      (entry tenInverse) Int.two (Int.ofNat_succ_ne_zero Nat.zero.succ) ten m
      (fun i j _ _ => IntRatio.equivalent_refl (IntRatio.value (tenGram i j) ((N i).mul (N j))))
      (fun i k hi hk => (ten_inverse.get i hi).get k hk))
    projective_factorsThrough_ten.mono

/-! ### The signed kernel -/

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem unitI_norm : Eq (Quaternion.mk Int.zero Int.one Int.zero Int.zero).normSq
    (Nat.zero.succ.mul Nat.zero.succ) := Omega.rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem unitJ_norm : Eq (Quaternion.mk Int.zero Int.zero Int.one Int.zero).normSq
    (Nat.zero.succ.mul Nat.zero.succ) := Omega.rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem unitK_norm : Eq (Quaternion.mk Int.zero Int.zero Int.zero Int.one).normSq
    (Nat.zero.succ.mul Nat.zero.succ) := Omega.rfl

/-- The five spinors `1, i, j, k, -1`. -/
def fiveSpinors : Row PythSpinor :=
  .cons PythSpinor.one
  (.cons (PythSpinor.ofNumerator ⟨Int.zero, Int.one, Int.zero, Int.zero⟩ Nat.zero unitI_norm)
  (.cons (PythSpinor.ofNumerator ⟨Int.zero, Int.zero, Int.one, Int.zero⟩ Nat.zero unitJ_norm)
  (.cons (PythSpinor.ofNumerator ⟨Int.zero, Int.zero, Int.zero, Int.one⟩ Nat.zero unitK_norm)
  (.cons PythSpinor.antipode .nil))))

/-- The spinor at an index, or `1` beyond the end of the list. -/
def fiveSpinor (i : Nat) : PythSpinor := fiveSpinors.get PythSpinor.one i

/-- A list of five integers. -/
def rowFive (a0 a1 a2 a3 a4 : Int) : Row Int :=
  .cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))))

/-- Four times the inverse of the matrix `1 + ⟨u, v⟩` of the five spinors. -/
def fiveInverse : Row (Row Int) :=
  let o := Int.zero
  let f := Int.ofNat five
  let t := Int.two.neg
  let c := Int.ofNat Nat.zero.succ.succ.succ.succ
  let h := Int.ofNat Nat.zero.succ.succ.succ
  .cons (rowFive f t t t h)
  (.cons (rowFive t c o o t)
  (.cons (rowFive t o c o t)
  (.cons (rowFive t o o c t)
  (.cons (rowFive h t t t f)
  (.nil)))))

/-- One plus the inner product of two spinors of the list. -/
def fiveGram (i j : Nat) : Int := Int.one.add ((fiveSpinor i).num.dot (fiveSpinor j).num)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem five_inverse : AllBelow (fun i => AllBelow (fun k =>
    Eq (sumRange Int.zero Int.add (fun j => (fiveGram i j).mul (entry fiveInverse j k)) five)
      (Bool.rec (motive := fun _ => Int) Int.zero (Int.ofNat Nat.zero.succ.succ.succ.succ)
        (Arithmetic.natEq i k))) five) five :=
  below_five
    (below_five rfl rfl rfl rfl rfl)
    (below_five rfl rfl rfl rfl rfl)
    (below_five rfl rfl rfl rfl rfl)
    (below_five rfl rfl rfl rfl rfl)
    (below_five rfl rfl rfl rfl rfl)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem five_radii : AllBelow (fun i => Eq (fiveSpinor i).radius Nat.zero.succ)
    five := below_five rfl rfl rfl rfl rfl

/-- The radius followed by the four numerator coordinates. -/
def affineCoordinates (p : PythSpinor) : Row Int :=
  .cons (Int.ofNat p.radius) (.cons p.num.w (.cons p.num.x (.cons p.num.y
  (.cons p.num.z .nil))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The radius product plus the inner product is a sum of five products. -/
theorem affine_dot_eq_sum (p q : PythSpinor) :
    Eq ((Int.ofNat (p.radius.mul q.radius)).add (p.num.dot q.num))
      (sumRange Int.zero Int.add (fun k => ((affineCoordinates p).get Int.zero k).mul
        ((affineCoordinates q).get Int.zero k)) five) :=
  let P := Quaternion.Polynomial.Coordinates.variables Nat.zero
  let Q := Quaternion.Polynomial.Coordinates.variables Nat.zero.succ.succ.succ.succ
  let R := Quaternion.Polynomial.Expr.var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ
  let S := Quaternion.Polynomial.Expr.var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ
  ((R.mul S).add (P.dot Q)).sound
    (((((Quaternion.Polynomial.Expr.zero.add (R.mul S)).add (P.w.mul Q.w)).add (P.x.mul Q.x)).add
      (P.y.mul Q.y)).add (P.z.mul Q.z))
    (.cons p.num.w (.cons p.num.x (.cons p.num.y (.cons p.num.z
      (.cons q.num.w (.cons q.num.x (.cons q.num.y (.cons q.num.z
        (.cons (Int.ofNat p.radius) (.cons (Int.ofNat q.radius) .nil)))))))))) rfl

private theorem double_succ (n : Nat) :
    Eq (n.succ.mul Nat.zero.succ.succ).pred.succ (n.succ.mul Nat.zero.succ.succ) :=
  succ_pred (product_ne_zero (Nat.succ_ne_zero n) (Nat.succ_ne_zero Nat.zero.succ))

/-- The signed kernel factors through the constant one and the four normalized coordinates. -/
theorem signed_factorsThrough_five : FactorsThrough PythSpinor.kappa_spin five :=
  let two := Nat.zero.succ.succ
  factorsThrough_of_integer PythSpinor.kappa_spin
    (fun p => (affineCoordinates p).get Int.zero) (fun q => (affineCoordinates q).get Int.zero)
    (fun p => p.radiusPred) (fun q => (q.radius.mul two).pred) five
    (fun p q => Eq.subst (motive := IntRatio.Equivalent (PythSpinor.kappa_spin p q))
      (Eq.map₂ IntRatio.value (affine_dot_eq_sum p q)
        ((Nat.mul_assoc p.radius q.radius two).trans
          (congrArg p.radius.mul (double_succ q.radiusPred).symm)))
      (IntRatio.equivalent_refl (PythSpinor.kappa_spin p q)))

/-- The signed kernel factors through `m` rational coordinates exactly when `5 ≤ m`: its rank is
five. -/
theorem signed_factorsThrough_iff (m : Nat) :
    Iff (FactorsThrough PythSpinor.kappa_spin m) (Nat.le five m) :=
  let one := Nat.zero.succ
  let two := one.succ
  Iff.intro
    (le_of_factorsThrough PythSpinor.kappa_spin fiveSpinor (fun _ => one) (fun _ => two)
      (fun _ => Nat.succ_ne_zero Nat.zero) (fun _ => Nat.succ_ne_zero one) fiveGram
      (entry fiveInverse) (Int.ofNat two.succ.succ) (Int.ofNat_succ_ne_zero two.succ)
      five m
      (fun i j hi hj =>
        let form := fun r s : Nat => IntRatio.value
          ((Int.ofNat (r.mul s)).add ((fiveSpinor i).num.dot (fiveSpinor j).num))
          ((r.mul s).mul two)
        have e : Eq (form (fiveSpinor i).radius (fiveSpinor j).radius) (form one one) :=
          Eq.map₂ form (five_radii.get i hi) (five_radii.get j hj)
        Eq.subst (motive := IntRatio.Equivalent
            (PythSpinor.kappa_spin (fiveSpinor i) (fiveSpinor j))) e
          (IntRatio.equivalent_refl
            (PythSpinor.kappa_spin (fiveSpinor i) (fiveSpinor j))))
      (fun i k hi hk => (five_inverse.get i hi).get k hk))
    signed_factorsThrough_five.mono

end Omega.KernelRank

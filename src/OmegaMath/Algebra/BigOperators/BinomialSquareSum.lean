/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Algebra.NaturalSignedBinomial
public import OmegaMath.Algebra.BigOperators.RangeRing
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

The central binomial square sum by a finite telescoping certificate.
Only Pascal computation, integer ring identities, and ordered range sums are used.
-/

noncomputable section
@[expose] public section

namespace Omega.BinomialSquareSum

open Polynomial

def c (n j : Nat) : Int := Int.ofNat (Nat.choose n j)

def squareSum (n : Nat) : Int :=
  sumRange Int.zero Int.add (fun j => Int.square (c n j)) n.succ

private def two : Int := Int.one.add Int.one
private def odd (n : Nat) : Int := ((Int.ofNat n).add (Int.ofNat n)).add Int.one
private def rate (n : Nat) : Int := two.mul (odd n)
private def gc (n j : Int) : Int := ((j.add j).sub ((n.add n).add n)).sub Int.one
private def G (n : Nat) : Nat → Int :=
  Nat.rec Int.zero (fun j _ => (gc (Int.ofNat n) (Int.ofNat j)).mul (Int.square (c n j)))

private def gcExpr (n j : Expr) : Expr :=
  .sub (.sub (.add j j) (.add (.add n n) n)) .one

private def rateExpr (n : Expr) : Expr := .mul .two (.add (.add n n) .one)

private theorem cast_succ (n : Nat) :
    Eq (Int.ofNat n.succ) ((Int.ofNat n).add Int.one) :=
  (congrArg Int.ofNat (Nat.add_one n).symm).trans
    (Int.ofNat_add_ofNat n Nat.zero.succ).symm

private theorem c_zero (n : Nat) : Eq (c n Nat.zero) Int.one :=
  congrArg Int.ofNat (Nat.choose_zero_right n)

private theorem c_zero_succ (j : Nat) : Eq (c Nat.zero j.succ) Int.zero :=
  congrArg Int.ofNat (Nat.choose_zero_succ j)

private theorem c_pascal (n j : Nat) :
    Eq (c n.succ j.succ) ((c n j).add (c n j.succ)) :=
  (congrArg Int.ofNat (Nat.choose_succ_succ n j)).trans
    (Int.ofNat_add_ofNat (Nat.choose n j) (Nat.choose n j.succ)).symm

private theorem c_next_zero (n : Nat) : Eq (c n n.succ) Int.zero :=
  congrArg Int.ofNat (SignedBinomial.choose_next_zero n)

private theorem c_one (n : Nat) : Eq (c n Nat.zero.succ) (Int.ofNat n) :=
  Nat.rec (motive := fun n => Eq (c n Nat.zero.succ) (Int.ofNat n))
    (c_zero_succ Nat.zero)
    (fun n ih => (c_pascal n Nat.zero).trans
      ((Eq.map₂ Int.add (c_zero n) ih).trans
        ((Int.add_comm Int.one (Int.ofNat n)).trans (cast_succ n).symm))) n

private theorem weighted_zero (n : Nat) :
    Eq ((Int.ofNat Nat.zero.succ).mul (c n.succ Nat.zero.succ))
      ((Int.ofNat n.succ).mul (c n Nat.zero)) :=
  (congrArg Int.one.mul (c_one n.succ)).trans
    ((Int.one_mul (Int.ofNat n.succ)).trans
      ((Int.mul_one (Int.ofNat n.succ)).symm.trans
        (congrArg (Int.ofNat n.succ).mul (c_zero n)).symm))

/-- The induction algebra uses variables K,N,A,B,C,D, but every certificate has at most four. -/
private theorem weighted_step (K N A B C D : Int)
    (hA : Eq A (C.add D)) (h1 : Eq (K.mul A) (N.mul C))
    (h2 : Eq ((K.add Int.one).mul B) (N.mul D)) :
    Eq ((K.add Int.one).mul (A.add B)) ((N.add Int.one).mul A) :=
  let vars0 := Variables.cons K (.cons A (.cons B (Variables.nil intRing)))
  have split : Eq ((K.add Int.one).mul (A.add B))
      (((K.mul A).add A).add ((K.add Int.one).mul B)) :=
    prove intRing intRingLaws vars0 (.mul (.add e0 .one) (.add e1 e2))
      (.add (.add (.mul e0 e1) e1) (.mul (.add e0 .one) e2)) rfl
  let vars1 := Variables.cons N (.cons C (.cons D (.cons A (Variables.nil intRing))))
  have collect : Eq (((N.mul C).add A).add (N.mul D)) ((N.mul (C.add D)).add A) :=
    prove intRing intRingLaws vars1 (.add (.add (.mul e0 e1) e3) (.mul e0 e2))
      (.add (.mul e0 (.add e1 e2)) e3) rfl
  let vars2 := Variables.cons N (.cons A (Variables.nil intRing))
  have finish : Eq ((N.mul A).add A) ((N.add Int.one).mul A) :=
    prove intRing intRingLaws vars2 (.add (.mul e0 e1) e1) (.mul (.add e0 .one) e1) rfl
  split.trans ((Eq.map₂ Int.add (Eq.map₂ Int.add h1 rfl) h2).trans
    (collect.trans ((congrArg (fun x : Int => (N.mul x).add A) hA.symm).trans finish)))

/-- Weighted Pascal: (k+1) choose(n+1,k+1) = (n+1) choose(n,k), in exact integers. -/
theorem weighted_pascal (n k : Nat) :
    Eq ((Int.ofNat k.succ).mul (c n.succ k.succ))
      ((Int.ofNat n.succ).mul (c n k)) :=
  Nat.rec (motive := fun n => ∀ k,
    Eq ((Int.ofNat k.succ).mul (c n.succ k.succ))
      ((Int.ofNat n.succ).mul (c n k)))
    (fun k => Nat.rec (motive := fun k =>
      Eq ((Int.ofNat k.succ).mul (c Nat.zero.succ k.succ))
        ((Int.ofNat Nat.zero.succ).mul (c Nat.zero k)))
      (weighted_zero Nat.zero)
      (fun k _ =>
        have hz : Eq (c Nat.zero.succ k.succ.succ) Int.zero :=
          (c_pascal Nat.zero k.succ).trans
            ((Eq.map₂ Int.add (c_zero_succ k) (c_zero_succ k.succ)).trans (Int.add_zero Int.zero))
        (congrArg (Int.ofNat k.succ.succ).mul hz).trans
          ((Int.mul_zero (Int.ofNat k.succ.succ)).trans
            ((Int.mul_zero Int.one).symm.trans
              (congrArg Int.one.mul (c_zero_succ k)).symm))) k)
    (fun n ih k => Nat.rec (motive := fun k =>
      Eq ((Int.ofNat k.succ).mul (c n.succ.succ k.succ))
        ((Int.ofNat n.succ.succ).mul (c n.succ k)))
      (weighted_zero n.succ)
      (fun k _ =>
        let K := Int.ofNat k.succ
        let N := Int.ofNat n.succ
        let A := c n.succ k.succ
        let B := c n.succ k.succ.succ
        let C := c n k
        let D := c n k.succ
        have h2 : Eq ((K.add Int.one).mul B) (N.mul D) :=
          (congrArg (fun x : Int => x.mul B) (cast_succ k.succ)).symm.trans (ih k.succ)
        (Eq.map₂ Int.mul (cast_succ k.succ) (c_pascal n.succ k.succ)).trans
          ((weighted_step K N A B C D (c_pascal n k) (ih k) h2).trans
            (congrArg (fun x : Int => x.mul A) (cast_succ n.succ)).symm)) k) n k

/-- Four variables n,k,A,B; the defect factors by weighted Pascal. -/
private theorem local_algebra (n k A B : Int)
    (hF : Eq ((k.add Int.one).mul (A.add B)) ((n.add Int.one).mul B)) :
    Eq
      (((n.add Int.one).mul (Int.square (A.add B))).sub
        ((two.mul ((n.add n).add Int.one)).mul (Int.square A)))
      (((gc n (k.add Int.one)).mul (Int.square A)).sub ((gc n k).mul (Int.square B))) :=
  let vars := Variables.cons n (.cons k (.cons A (.cons B (Variables.nil intRing))))
  let lhs := Expr.sub (.mul (.add e0 .one) (Expr.add e2 e3).square)
    (.mul (rateExpr e0) e2.square)
  let rhs := Expr.sub (.mul (gcExpr e0 (.add e1 .one)) e2.square)
    (.mul (gcExpr e0 e1) e3.square)
  have defect : Eq
      ((((n.add Int.one).mul (Int.square (A.add B))).sub
        ((two.mul ((n.add n).add Int.one)).mul (Int.square A))).sub
        (((gc n (k.add Int.one)).mul (Int.square A)).sub ((gc n k).mul (Int.square B))))
      ((two.mul (A.sub B)).mul
        (((n.add Int.one).mul B).sub ((k.add Int.one).mul (A.add B)))) :=
    prove intRing intRingLaws vars (.sub lhs rhs)
      (.mul (.mul .two (.sub e2 e3))
        (.sub (.mul (.add e0 .one) e3) (.mul (.add e1 .one) (.add e2 e3)))) rfl
  Int.sub_eq_zero.mp (defect.trans
    ((congrArg (two.mul (A.sub B)).mul (Int.sub_eq_zero.mpr hF.symm)).trans
      (Int.mul_zero (two.mul (A.sub B)))))

private def L (n j : Nat) : Int :=
  ((Int.ofNat n.succ).mul (Int.square (c n.succ j))).sub ((rate n).mul (Int.square (c n j)))

private theorem local_identity (n j : Nat) :
    Eq (L n j) ((G n j.succ).sub (G n j)) :=
  Nat.rec (motive := fun j => Eq (L n j) ((G n j.succ).sub (G n j)))
    (let N := Int.ofNat n
     have leftNormal : Eq (L n Nat.zero)
         (((N.add Int.one).mul (Int.square Int.one)).sub ((rate n).mul (Int.square Int.one))) :=
       Eq.map₂ Int.sub
         (Eq.map₂ Int.mul (cast_succ n) (congrArg Int.square (c_zero n.succ)))
         (congrArg (rate n).mul (congrArg Int.square (c_zero n)))
     have rightNormal : Eq ((G n Nat.zero.succ).sub (G n Nat.zero))
         (((gc N Int.zero).mul (Int.square Int.one)).sub Int.zero) :=
       congrArg (fun x : Int => ((gc N Int.zero).mul (Int.square x)).sub Int.zero) (c_zero n)
     let vars := Variables.cons N (Variables.nil intRing)
     have identity : Eq
         (((N.add Int.one).mul (Int.square Int.one)).sub ((rate n).mul (Int.square Int.one)))
         (((gc N Int.zero).mul (Int.square Int.one)).sub Int.zero) :=
       prove intRing intRingLaws vars
         (.sub (.mul (.add e0 .one) (.square .one)) (.mul (rateExpr e0) (.square .one)))
         (.sub (.mul (gcExpr e0 .zero) (.square .one)) .zero) rfl
     leftNormal.trans (identity.trans rightNormal.symm))
    (fun k _ =>
      let N := Int.ofNat n
      let K := Int.ofNat k
      let A := c n k.succ
      let B := c n k
      have hChoose : Eq (c n.succ k.succ) (A.add B) :=
        (c_pascal n k).trans (Int.add_comm B A)
      have hF : Eq ((K.add Int.one).mul (A.add B)) ((N.add Int.one).mul B) :=
        (Eq.map₂ Int.mul (cast_succ k) hChoose).symm.trans
          ((weighted_pascal n k).trans
            (congrArg (fun x : Int => x.mul B) (cast_succ n)))
      have leftNormal : Eq (L n k.succ)
          (((N.add Int.one).mul (Int.square (A.add B))).sub ((rate n).mul (Int.square A))) :=
        Eq.map₂ Int.sub
          (Eq.map₂ Int.mul (cast_succ n) (congrArg Int.square hChoose)) rfl
      have rightNormal : Eq ((G n k.succ.succ).sub (G n k.succ))
          (((gc N (K.add Int.one)).mul (Int.square A)).sub ((gc N K).mul (Int.square B))) :=
        Eq.map₂ Int.sub
          (congrArg (fun x : Int => (gc N x).mul (Int.square A)) (cast_succ k)) rfl
      leftNormal.trans ((local_algebra N K A B hF).trans rightNormal.symm)) j

private theorem telescopes (g : Nat → Int) (n : Nat) :
    Eq (sumRange Int.zero Int.add (fun j => (g j.succ).sub (g j)) n)
      ((g n).sub (g Nat.zero)) :=
  Nat.rec (motive := fun n =>
    Eq (sumRange Int.zero Int.add (fun j => (g j.succ).sub (g j)) n)
      ((g n).sub (g Nat.zero)))
    (Int.sub_self (g Nat.zero)).symm
    (fun n ih =>
      let vars := Variables.cons (g n) (.cons (g n.succ) (.cons (g Nat.zero) (Variables.nil intRing)))
      (congrArg (fun x : Int => x.add ((g n.succ).sub (g n))) ih).trans
        (prove intRing intRingLaws vars (.add (.sub e0 e2) (.sub e1 e0)) (.sub e1 e2) rfl)) n

private theorem sum_mul_left (a : Int) (f : Nat → Int) (n : Nat) :
    Eq (sumRange Int.zero Int.add (fun j => a.mul (f j)) n)
      (a.mul (sumRange Int.zero Int.add f n)) :=
  Nat.rec (motive := fun n =>
    Eq (sumRange Int.zero Int.add (fun j => a.mul (f j)) n)
      (a.mul (sumRange Int.zero Int.add f n)))
    (Int.mul_zero a).symm
    (fun n ih => (congrArg (fun x : Int => x.add (a.mul (f n))) ih).trans
      (Int.mul_add a (sumRange Int.zero Int.add f n) (f n)).symm) n

private theorem last_square_zero (n : Nat) : Eq (Int.square (c n n.succ)) Int.zero :=
  (congrArg Int.square (c_next_zero n)).trans (Int.mul_zero Int.zero)

private theorem square_sum_trim (n : Nat) :
    Eq (sumRange Int.zero Int.add (fun j => Int.square (c n j)) n.succ.succ) (squareSum n) :=
  (congrArg (squareSum n).add (last_square_zero n)).trans (Int.add_zero (squareSum n))

private theorem G_end (n : Nat) : Eq (G n n.succ.succ) Int.zero :=
  (congrArg (gc (Int.ofNat n) (Int.ofNat n.succ)).mul (last_square_zero n)).trans
    (Int.mul_zero (gc (Int.ofNat n) (Int.ofNat n.succ)))

private theorem square_sum_recurrence (n : Nat) :
    Eq ((Int.ofNat n.succ).mul (squareSum n.succ)) ((rate n).mul (squareSum n)) :=
  let bound := n.succ.succ
  have sumZero : Eq (sumRange Int.zero Int.add (L n) bound) Int.zero :=
    (RangeRing.sum_congr intRing intRingLaws (L n)
      (fun j => (G n j.succ).sub (G n j)) (local_identity n) bound).trans
      ((telescopes (G n) bound).trans
        ((Eq.map₂ Int.sub (G_end n) rfl).trans (Int.sub_self Int.zero)))
  have normalize : Eq (sumRange Int.zero Int.add (L n) bound)
      (((Int.ofNat n.succ).mul (squareSum n.succ)).sub ((rate n).mul (squareSum n))) :=
    (RangeRing.sum_sub intRing intRingLaws
      (fun j => (Int.ofNat n.succ).mul (Int.square (c n.succ j)))
      (fun j => (rate n).mul (Int.square (c n j))) bound).trans
      ((Eq.map₂ Int.sub
        (sum_mul_left (Int.ofNat n.succ) (fun j => Int.square (c n.succ j)) bound)
        (sum_mul_left (rate n) (fun j => Int.square (c n j)) bound)).trans
        (congrArg (fun x : Int =>
          ((Int.ofNat n.succ).mul (squareSum n.succ)).sub ((rate n).mul x))
          (square_sum_trim n)))
  Int.sub_eq_zero.mp (normalize.symm.trans sumZero)

private def central (n : Nat) : Int := c (n.add n) n

private theorem doubled_succ (n : Nat) : Eq (n.succ.add n.succ) (n.add n).succ.succ :=
  (Nat.succ_add n n.succ).trans (congrArg Nat.succ (Nat.add_succ n n))

private theorem cast_double_succ (n : Nat) :
    Eq (Int.ofNat (n.add n).succ.succ) ((Int.ofNat n.succ).add (Int.ofNat n.succ)) :=
  (congrArg Int.ofNat (doubled_succ n)).symm.trans
    (Int.ofNat_add_ofNat n.succ n.succ).symm

private theorem cast_odd (n : Nat) : Eq (Int.ofNat (n.add n).succ) (odd n) :=
  (cast_succ (n.add n)).trans
    (congrArg (fun x : Int => x.add Int.one) (Int.ofNat_add_ofNat n n).symm)

/-- Only weighted adjacent coefficients are compared, so no cancellation is needed here. -/
private theorem weighted_odd_balance (N A B : Int)
    (h : Eq (N.mul (B.add A)) ((N.add N).mul B)) : Eq (N.mul A) (N.mul B) :=
  let vars := Variables.cons N (.cons A (.cons B (Variables.nil intRing)))
  have identity : Eq ((N.mul A).sub (N.mul B))
      ((N.mul (B.add A)).sub ((N.add N).mul B)) :=
    prove intRing intRingLaws vars (.sub (.mul e0 e1) (.mul e0 e2))
      (.sub (.mul e0 (.add e2 e1)) (.mul (.add e0 e0) e2)) rfl
  Int.sub_eq_zero.mp (identity.trans
    ((congrArg (fun x : Int => x.sub ((N.add N).mul B)) h).trans
      (Int.sub_self ((N.add N).mul B))))

private theorem central_recurrence (n : Nat) :
    Eq ((Int.ofNat n.succ).mul (central n.succ)) ((rate n).mul (central n)) :=
  let N := Int.ofNat n.succ
  let A := c (n.add n).succ n.succ
  let B := c (n.add n).succ n
  let D := c (n.add n).succ.succ n.succ
  have pascal : Eq D (B.add A) := c_pascal (n.add n).succ n
  have Fodd : Eq (N.mul D) ((N.add N).mul B) :=
    (weighted_pascal (n.add n).succ n).trans
      (congrArg (fun x : Int => x.mul B) (cast_double_succ n))
  have balance : Eq (N.mul A) (N.mul B) :=
    weighted_odd_balance N A B
      ((congrArg N.mul pascal).symm.trans Fodd)
  have Feven : Eq (N.mul A) ((odd n).mul (central n)) :=
    (weighted_pascal (n.add n) n).trans
      (congrArg (fun x : Int => x.mul (central n)) (cast_odd n))
  have index : Eq (central n.succ) D :=
    congrArg (fun upper : Nat => c upper n.succ) (doubled_succ n)
  let vars := Variables.cons (odd n) (.cons (central n) (Variables.nil intRing))
  have finish : Eq (((odd n).mul (central n)).add ((odd n).mul (central n)))
      ((rate n).mul (central n)) :=
    prove intRing intRingLaws vars (.add (.mul e0 e1) (.mul e0 e1))
      (.mul (.mul .two e0) e1) rfl
  (congrArg N.mul index).trans
    (Fodd.trans ((Int.add_mul N N B).trans
      ((Eq.map₂ Int.add balance.symm balance.symm).trans
        ((Eq.map₂ Int.add Feven Feven).trans finish))))

private theorem square_sum_zero : Eq (squareSum Nat.zero) Int.one :=
  (congrArg (fun x : Int => Int.zero.add (Int.square x)) (c_zero Nat.zero)).trans
    (prove intRing intRingLaws (Variables.nil intRing) (.add .zero (.square .one)) .one rfl)

private theorem central_zero : Eq (central Nat.zero) Int.one :=
  (congrArg (fun upper : Nat => c upper Nat.zero) (Nat.add_zero Nat.zero)).trans (c_zero Nat.zero)

/-- The central binomial square sum; no Vandermonde or subset framework is assumed. -/
theorem sum_square_eq_central (n : Nat) : Eq (squareSum n) (c (n.add n) n) :=
  Nat.rec (motive := fun n => Eq (squareSum n) (central n))
    (square_sum_zero.trans central_zero.symm)
    (fun n ih => Int.eq_of_mul_eq_mul_left (Int.ofNat_succ_ne_zero n)
      ((square_sum_recurrence n).trans
        ((congrArg (rate n).mul ih).trans (central_recurrence n).symm))) n

/-- The exact integer statement consumed by the coefficient norm bound. -/
theorem sum_square (n : Nat) :
    Eq (sumRange Int.zero Int.add (fun j => Int.square (Int.ofNat (Nat.choose n j))) n.succ)
      (Int.ofNat (Nat.choose (n.add n) n)) :=
  sum_square_eq_central n

private theorem c_diagonal (n : Nat) : Eq (c n n) Int.one :=
  Nat.rec (motive := fun n => Eq (c n n) Int.one)
    (c_zero Nat.zero)
    (fun n ih => (c_pascal n n).trans
      ((Eq.map₂ Int.add ih (c_next_zero n)).trans (Int.add_zero Int.one))) n

/-- Excluding the monic leading coefficient gives precisely the required central constant. -/
theorem sum_square_drop_last (n : Nat) :
    Eq (sumRange Int.zero Int.add (fun j => Int.square (c n j)) n)
      ((c (n.add n) n).sub Int.one) :=
  let lower := sumRange Int.zero Int.add (fun j => Int.square (c n j)) n
  have last : Eq (Int.square (c n n)) Int.one :=
    (congrArg Int.square (c_diagonal n)).trans (Int.mul_one Int.one)
  have full : Eq (squareSum n) (lower.add Int.one) :=
    congrArg lower.add last
  let vars := Variables.cons lower (Variables.nil intRing)
  have cancel : Eq ((lower.add Int.one).sub Int.one) lower :=
    prove intRing intRingLaws vars (.sub (.add e0 .one) .one) e0 rfl
  cancel.symm.trans (congrArg (fun x : Int => x.sub Int.one)
    (full.symm.trans (sum_square_eq_central n)))

/-- The first off-edge coefficient, using the already proved Pascal induction. -/
theorem coefficient_one (n : Nat) : Eq (c n Nat.zero.succ) (Int.ofNat n) :=
  c_one n

/-- The opposite off-edge coefficient, derived from Pascal and the monic diagonal. -/
theorem coefficient_before_diagonal (n : Nat) :
    Eq (c n.succ n) (Int.ofNat n.succ) :=
  Nat.rec (motive := fun n => Eq (c n.succ n) (Int.ofNat n.succ))
    (c_zero Nat.zero.succ)
    (fun n ih => (c_pascal n.succ n).trans
      ((Eq.map₂ Int.add ih (c_diagonal n.succ)).trans (cast_succ n.succ).symm)) n

end Omega.BinomialSquareSum

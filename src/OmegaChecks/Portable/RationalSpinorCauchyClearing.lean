/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Ternion.Heap.Spinor

/-!
Finite signed consumers of positive-denominator Cauchy clearing.

The direct rate uses the unreduced pair (T*R,U*S). Two successive integer
clearings give twice its address triple and four times its actual Phi fields.
The chronological transport uses the actual intermediate spinor.
-/

noncomputable section

namespace OmegaChecks.Portable.RationalSpinorCauchyClearing

open Omega
open Omega.Quaternion.Polynomial

private def clearDen (r s d : Nat) : Nat := (((2 : Nat).mul r).mul s).mul d

private def clearCoord (r s a b : Int) : Int :=
  (((Int.square r).add (Int.square s)).mul a).add
    (((Int.square r).sub (Int.square s)).mul b)

private def intDen (r s d : Int) : Int := ((Int.two.mul r).mul s).mul d

private theorem input_nonzero (d : Nat) (a b : Int) (hd : Not (Eq d Nat.zero)) :
    (Quaternion.mk (Int.ofNat d) a b Int.zero).Nonzero :=
  fun h => hd (Int.ofNat_inj.mp h.left)

private theorem clear_den_nonzero (r s d : Nat)
    (hr : Not (Eq r Nat.zero)) (hs : Not (Eq s Nat.zero))
    (hd : Not (Eq d Nat.zero)) : Not (Eq (clearDen r s d) Nat.zero) :=
  Ternion.nat_mul_ne_zero
    (Ternion.nat_mul_ne_zero
      (Ternion.nat_mul_ne_zero (Nat.succ_ne_zero Nat.one) hr) hs) hd

private theorem cast_clear_den (r s d : Nat) :
    Eq (Int.ofNat (clearDen r s d)) (intDen (Int.ofNat r) (Int.ofNat s) (Int.ofNat d)) :=
  (Int.ofNat_mul_ofNat (((2 : Nat).mul r).mul s) d).symm.trans
    (congrArg (fun x : Int => x.mul (Int.ofNat d))
      ((Int.ofNat_mul_ofNat ((2 : Nat).mul r) s).symm.trans
        (congrArg (fun x : Int => x.mul (Int.ofNat s))
          (Int.ofNat_mul_ofNat 2 r).symm)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem coordinate_comp (r s t u a b : Int) :
    Eq (clearCoord t u (clearCoord r s a b) (clearCoord r s b a))
      (Int.two.mul (clearCoord (t.mul r) (u.mul s) a b)) :=
  let R := Expr.var Nat.zero
  let S := Expr.var Nat.zero.succ
  let T := Expr.var Nat.zero.succ.succ
  let U := Expr.var Nat.zero.succ.succ.succ
  let A := Expr.var Nat.zero.succ.succ.succ.succ
  let B := Expr.var Nat.zero.succ.succ.succ.succ.succ
  let f := fun (x y v w : Expr) =>
    ((x.sq.add y.sq).mul v).add ((x.sq.sub y.sq).mul w)
  (f T U (f R S A B) (f R S B A)).sound
    (Expr.one.double.mul (f (T.mul R) (U.mul S) A B))
    (.cons r (.cons s (.cons t (.cons u (.cons a (.cons b .nil)))))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem denominator_comp_int (r s t u d : Int) :
    Eq (intDen t u (intDen r s d))
      (Int.two.mul (intDen (t.mul r) (u.mul s) d)) :=
  let R := Expr.var Nat.zero
  let S := Expr.var Nat.zero.succ
  let T := Expr.var Nat.zero.succ.succ
  let U := Expr.var Nat.zero.succ.succ.succ
  let D := Expr.var Nat.zero.succ.succ.succ.succ
  let two := Expr.one.double
  let f := fun (x y z : Expr) => ((two.mul x).mul y).mul z
  (f T U (f R S D)).sound (two.mul (f (T.mul R) (U.mul S) D))
    (.cons r (.cons s (.cons t (.cons u (.cons d .nil))))) rfl

private theorem denominator_comp (r s t u d : Nat) :
    Eq (clearDen t u (clearDen r s d))
      ((2 : Nat).mul (clearDen (t.mul r) (u.mul s) d)) :=
  let R := Int.ofNat r
  let S := Int.ofNat s
  let T := Int.ofNat t
  let U := Int.ofNat u
  let D := Int.ofNat d
  let direct := clearDen (t.mul r) (u.mul s) d
  have left : Eq (Int.ofNat (clearDen t u (clearDen r s d)))
      (intDen T U (intDen R S D)) :=
    (cast_clear_den t u (clearDen r s d)).trans
      (congrArg (intDen T U) (cast_clear_den r s d))
  have right : Eq (Int.ofNat direct) (intDen (T.mul R) (U.mul S) D) :=
    (cast_clear_den (t.mul r) (u.mul s) d).trans
      (Eq.map₂ (fun x y : Int => intDen x y D)
        (Int.ofNat_mul_ofNat t r).symm (Int.ofNat_mul_ofNat u s).symm)
  Int.ofNat_inj.mp
    (left.trans ((denominator_comp_int R S T U D).trans
      ((congrArg Int.two.mul right.symm).trans (Int.ofNat_mul_ofNat 2 direct))))

private theorem coordinate_comp_nat (r s t u : Nat) (a b : Int) :
    Eq (clearCoord (Int.ofNat t) (Int.ofNat u)
        (clearCoord (Int.ofNat r) (Int.ofNat s) a b)
        (clearCoord (Int.ofNat r) (Int.ofNat s) b a))
      (Int.two.mul (clearCoord (Int.ofNat (t.mul r)) (Int.ofNat (u.mul s)) a b)) :=
  (coordinate_comp (Int.ofNat r) (Int.ofNat s) (Int.ofNat t) (Int.ofNat u) a b).trans
    (congrArg Int.two.mul
      (Eq.map₂ (fun x y : Int => clearCoord x y a b)
        (Int.ofNat_mul_ofNat t r) (Int.ofNat_mul_ofNat u s)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem scaled_real (k a b c d : Int) :
    Eq ((Int.square (k.mul a)).sub
        ((Int.square (k.mul b)).add ((Int.square (k.mul c)).add (Int.square (k.mul d)))))
      ((Int.square k).mul
        ((Int.square a).sub ((Int.square b).add ((Int.square c).add (Int.square d))))) :=
  let K := Expr.var Nat.zero
  let A := Expr.var Nat.zero.succ
  let B := Expr.var Nat.zero.succ.succ
  let C := Expr.var Nat.zero.succ.succ.succ
  let D := Expr.var Nat.zero.succ.succ.succ.succ
  ((K.mul A).sq.sub ((K.mul B).sq.add ((K.mul C).sq.add (K.mul D).sq))).sound
    (K.sq.mul (A.sq.sub (B.sq.add (C.sq.add D.sq))))
    (.cons k (.cons a (.cons b (.cons c (.cons d .nil))))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem scaled_imaginary (k a b : Int) :
    Eq ((Int.two.mul (k.mul a)).mul (k.mul b))
      ((Int.square k).mul ((Int.two.mul a).mul b)) :=
  let K := Expr.var Nat.zero
  let A := Expr.var Nat.zero.succ
  let B := Expr.var Nat.zero.succ.succ
  let two := Expr.one.double
  ((two.mul (K.mul A)).mul (K.mul B)).sound
    (K.sq.mul ((two.mul A).mul B)) (.cons k (.cons a (.cons b .nil))) rfl

private theorem lift_num_scaled (k a b c d : Int) :
    Eq (PythSpinor.liftNum (k.mul a) (k.mul b) (k.mul c) (k.mul d))
      (Quaternion.scale (Int.square k) (PythSpinor.liftNum a b c d)) :=
  Quaternion.ext (scaled_real k a b c d) (scaled_imaginary k a b)
    (scaled_imaginary k a c) (scaled_imaginary k a d)

private theorem radius_cast (a b c d : Int) :
    Eq (Int.ofNat (PythSpinor.liftRadius a b c d))
      ((Int.square a).add ((Int.square b).add ((Int.square c).add (Int.square d)))) :=
  Eq.map₂ Int.add Int.natAbs_mul_self
    (Eq.map₂ Int.add Int.natAbs_mul_self
      (Eq.map₂ Int.add Int.natAbs_mul_self Int.natAbs_mul_self))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem scaled_squares (k a b c d : Int) :
    Eq ((Int.square (k.mul a)).add
        ((Int.square (k.mul b)).add ((Int.square (k.mul c)).add (Int.square (k.mul d)))))
      ((Int.square k).mul
        ((Int.square a).add ((Int.square b).add ((Int.square c).add (Int.square d))))) :=
  let K := Expr.var Nat.zero
  let A := Expr.var Nat.zero.succ
  let B := Expr.var Nat.zero.succ.succ
  let C := Expr.var Nat.zero.succ.succ.succ
  let D := Expr.var Nat.zero.succ.succ.succ.succ
  ((K.mul A).sq.add ((K.mul B).sq.add ((K.mul C).sq.add (K.mul D).sq))).sound
    (K.sq.mul (A.sq.add (B.sq.add (C.sq.add D.sq))))
    (.cons k (.cons a (.cons b (.cons c (.cons d .nil))))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem square_two : Eq (Int.square Int.two) (Int.ofNat 4) :=
  Int.ofNat_mul_ofNat 2 2

private theorem lift_radius_double (a b c d : Int) :
    Eq (PythSpinor.liftRadius (Int.two.mul a) (Int.two.mul b) (Int.two.mul c) (Int.two.mul d))
      ((4 : Nat).mul (PythSpinor.liftRadius a b c d)) :=
  Int.ofNat_inj.mp
    ((radius_cast (Int.two.mul a) (Int.two.mul b) (Int.two.mul c) (Int.two.mul d)).trans
      ((scaled_squares Int.two a b c d).trans
        ((Eq.map₂ Int.mul square_two (radius_cast a b c d).symm).trans
          (Int.ofNat_mul_ofNat 4 (PythSpinor.liftRadius a b c d)))))

private theorem phi_fields_from_double (a b c a₂ b₂ c₂ : Int)
    (ha : Eq a₂ (Int.two.mul a)) (hb : Eq b₂ (Int.two.mul b))
    (hc : Eq c₂ (Int.two.mul c))
    (h₂ : (Quaternion.mk a₂ b₂ c₂ Int.zero).Nonzero)
    (h : (Quaternion.mk a b c Int.zero).Nonzero) :
    And
      (Eq (PythSpinor.Phi a₂ b₂ c₂ Int.zero h₂).num
        (Quaternion.scale (Int.ofNat 4) (PythSpinor.Phi a b c Int.zero h).num))
      (Eq (PythSpinor.Phi a₂ b₂ c₂ Int.zero h₂).radius
        ((4 : Nat).mul (PythSpinor.Phi a b c Int.zero h).radius)) :=
  have source := PythSpinor.phi_coordinates a₂ b₂ c₂ Int.zero h₂
  have target := PythSpinor.phi_coordinates a b c Int.zero h
  have numArgs : Eq (PythSpinor.liftNum a₂ b₂ c₂ Int.zero)
      (PythSpinor.liftNum (Int.two.mul a) (Int.two.mul b) (Int.two.mul c) Int.zero) :=
    (Eq.map₂ (fun x y : Int => PythSpinor.liftNum x y c₂ Int.zero) ha hb).trans
      (congrArg (fun z : Int => PythSpinor.liftNum (Int.two.mul a) (Int.two.mul b) z Int.zero) hc)
  have radiusArgs : Eq (PythSpinor.liftRadius a₂ b₂ c₂ Int.zero)
      (PythSpinor.liftRadius (Int.two.mul a) (Int.two.mul b) (Int.two.mul c) Int.zero) :=
    (Eq.map₂ (fun x y : Int => PythSpinor.liftRadius x y c₂ Int.zero) ha hb).trans
      (congrArg (fun z : Int => PythSpinor.liftRadius (Int.two.mul a) (Int.two.mul b) z Int.zero) hc)
  have numerator : Eq (PythSpinor.liftNum (Int.two.mul a) (Int.two.mul b) (Int.two.mul c) Int.zero)
      (Quaternion.scale (Int.ofNat 4) (PythSpinor.liftNum a b c Int.zero)) :=
    (congrArg (fun z : Int => PythSpinor.liftNum (Int.two.mul a) (Int.two.mul b) (Int.two.mul c) z)
      (Int.mul_zero Int.two)).symm.trans
        ((lift_num_scaled Int.two a b c Int.zero).trans
          (congrArg (fun k : Int => Quaternion.scale k (PythSpinor.liftNum a b c Int.zero)) square_two))
  have radius : Eq (PythSpinor.liftRadius (Int.two.mul a) (Int.two.mul b) (Int.two.mul c) Int.zero)
      ((4 : Nat).mul (PythSpinor.liftRadius a b c Int.zero)) :=
    (congrArg (fun z : Int => PythSpinor.liftRadius (Int.two.mul a) (Int.two.mul b) (Int.two.mul c) z)
      (Int.mul_zero Int.two)).symm.trans (lift_radius_double a b c Int.zero)
  And.intro
    (source.left.trans (numArgs.trans
      (numerator.trans (congrArg (Quaternion.scale (Int.ofNat 4)) target.left.symm))))
    (source.right.trans (radiusArgs.trans
      (radius.trans (congrArg (fun n : Nat => (4 : Nat).mul n) target.right.symm))))

private theorem equivalent_four (p q : PythSpinor)
    (num : Eq p.num (Quaternion.scale (Int.ofNat 4) q.num))
    (den : Eq p.radius ((4 : Nat).mul q.radius)) : PythSpinor.Equivalent p q :=
  (congrArg (Quaternion.scale (Int.ofNat q.radius)) num).trans
    ((Quaternion.scale_mul q.num (Int.ofNat q.radius) (Int.ofNat 4)).trans
      (congrArg (fun k : Int => Quaternion.scale k q.num)
        ((Int.mul_comm (Int.ofNat q.radius) (Int.ofNat 4)).trans
          ((Int.ofNat_mul_ofNat 4 q.radius).trans (congrArg Int.ofNat den.symm)))))

/-- All actual input quadruples are nonzero; signed coordinates need no extra hypothesis. -/
public theorem cleared_inputs_nonzero (R S T U D : Nat) (A B : Int)
    (hR : Not (Eq R Nat.zero)) (hS : Not (Eq S Nat.zero))
    (hT : Not (Eq T Nat.zero)) (hU : Not (Eq U Nat.zero))
    (hD : Not (Eq D Nat.zero)) :
    let r := Int.ofNat R
    let s := Int.ofNat S
    let t := Int.ofNat T
    let u := Int.ofNat U
    let D₁ := (((2 : Nat).mul R).mul S).mul D
    let A₁ := (((Int.square r).add (Int.square s)).mul A).add (((Int.square r).sub (Int.square s)).mul B)
    let B₁ := (((Int.square r).add (Int.square s)).mul B).add (((Int.square r).sub (Int.square s)).mul A)
    let D₂ := (((2 : Nat).mul T).mul U).mul D₁
    let A₂ := (((Int.square t).add (Int.square u)).mul A₁).add (((Int.square t).sub (Int.square u)).mul B₁)
    let B₂ := (((Int.square t).add (Int.square u)).mul B₁).add (((Int.square t).sub (Int.square u)).mul A₁)
    let tr := Int.ofNat (T.mul R)
    let us := Int.ofNat (U.mul S)
    let Dstar := (((2 : Nat).mul (T.mul R)).mul (U.mul S)).mul D
    let Astar := (((Int.square tr).add (Int.square us)).mul A).add (((Int.square tr).sub (Int.square us)).mul B)
    let Bstar := (((Int.square tr).add (Int.square us)).mul B).add (((Int.square tr).sub (Int.square us)).mul A)
    And (Quaternion.mk (Int.ofNat D) A B Int.zero).Nonzero
      (And (Quaternion.mk (Int.ofNat D₁) A₁ B₁ Int.zero).Nonzero
        (And (Quaternion.mk (Int.ofNat D₂) A₂ B₂ Int.zero).Nonzero
          (Quaternion.mk (Int.ofNat Dstar) Astar Bstar Int.zero).Nonzero)) :=
  let r := Int.ofNat R
  let s := Int.ofNat S
  let t := Int.ofNat T
  let u := Int.ofNat U
  let D₁ := clearDen R S D
  let A₁ := clearCoord r s A B
  let B₁ := clearCoord r s B A
  let D₂ := clearDen T U D₁
  let A₂ := clearCoord t u A₁ B₁
  let B₂ := clearCoord t u B₁ A₁
  let Dstar := clearDen (T.mul R) (U.mul S) D
  let Astar := clearCoord (Int.ofNat (T.mul R)) (Int.ofNat (U.mul S)) A B
  let Bstar := clearCoord (Int.ofNat (T.mul R)) (Int.ofNat (U.mul S)) B A
  have h₁ := clear_den_nonzero R S D hR hS hD
  have h₂ := clear_den_nonzero T U D₁ hT hU h₁
  have hs := clear_den_nonzero (T.mul R) (U.mul S) D
    (Ternion.nat_mul_ne_zero hT hR) (Ternion.nat_mul_ne_zero hU hS) hD
  And.intro (input_nonzero D A B hD)
    (And.intro (input_nonzero D₁ A₁ B₁ h₁)
      (And.intro (input_nonzero D₂ A₂ B₂ h₂) (input_nonzero Dstar Astar Bstar hs)))

/-- Two clearings are twice the direct clearing with unreduced combined rate. -/
public theorem two_step_coordinates (R S T U D : Nat) (A B : Int) :
    let r := Int.ofNat R
    let s := Int.ofNat S
    let t := Int.ofNat T
    let u := Int.ofNat U
    let D₁ := (((2 : Nat).mul R).mul S).mul D
    let A₁ := (((Int.square r).add (Int.square s)).mul A).add (((Int.square r).sub (Int.square s)).mul B)
    let B₁ := (((Int.square r).add (Int.square s)).mul B).add (((Int.square r).sub (Int.square s)).mul A)
    let D₂ := (((2 : Nat).mul T).mul U).mul D₁
    let A₂ := (((Int.square t).add (Int.square u)).mul A₁).add (((Int.square t).sub (Int.square u)).mul B₁)
    let B₂ := (((Int.square t).add (Int.square u)).mul B₁).add (((Int.square t).sub (Int.square u)).mul A₁)
    let tr := Int.ofNat (T.mul R)
    let us := Int.ofNat (U.mul S)
    let Dstar := (((2 : Nat).mul (T.mul R)).mul (U.mul S)).mul D
    let Astar := (((Int.square tr).add (Int.square us)).mul A).add (((Int.square tr).sub (Int.square us)).mul B)
    let Bstar := (((Int.square tr).add (Int.square us)).mul B).add (((Int.square tr).sub (Int.square us)).mul A)
    And (Eq D₂ ((2 : Nat).mul Dstar))
      (And (Eq A₂ (Int.two.mul Astar)) (Eq B₂ (Int.two.mul Bstar))) :=
  And.intro (denominator_comp R S T U D)
    (And.intro (coordinate_comp_nat R S T U A B) (coordinate_comp_nat R S T U B A))

/-- Actual Phi fields scale by four; the two signed laws use the actual middle endpoint. -/
public theorem cleared_two_step_transport (R S T U D : Nat) (A B : Int)
    (hR : Not (Eq R Nat.zero)) (hS : Not (Eq S Nat.zero))
    (hT : Not (Eq T Nat.zero)) (hU : Not (Eq U Nat.zero))
    (hD : Not (Eq D Nat.zero)) :
    let r := Int.ofNat R
    let s := Int.ofNat S
    let t := Int.ofNat T
    let u := Int.ofNat U
    let D₁ := (((2 : Nat).mul R).mul S).mul D
    let A₁ := (((Int.square r).add (Int.square s)).mul A).add (((Int.square r).sub (Int.square s)).mul B)
    let B₁ := (((Int.square r).add (Int.square s)).mul B).add (((Int.square r).sub (Int.square s)).mul A)
    let D₂ := (((2 : Nat).mul T).mul U).mul D₁
    let A₂ := (((Int.square t).add (Int.square u)).mul A₁).add (((Int.square t).sub (Int.square u)).mul B₁)
    let B₂ := (((Int.square t).add (Int.square u)).mul B₁).add (((Int.square t).sub (Int.square u)).mul A₁)
    let tr := Int.ofNat (T.mul R)
    let us := Int.ofNat (U.mul S)
    let Dstar := (((2 : Nat).mul (T.mul R)).mul (U.mul S)).mul D
    let Astar := (((Int.square tr).add (Int.square us)).mul A).add (((Int.square tr).sub (Int.square us)).mul B)
    let Bstar := (((Int.square tr).add (Int.square us)).mul B).add (((Int.square tr).sub (Int.square us)).mul A)
    let legal := cleared_inputs_nonzero R S T U D A B hR hS hT hU hD
    let p₀ := PythSpinor.Phi (Int.ofNat D) A B Int.zero legal.left
    let p₁ := PythSpinor.Phi (Int.ofNat D₁) A₁ B₁ Int.zero legal.right.left
    let p₂ := PythSpinor.Phi (Int.ofNat D₂) A₂ B₂ Int.zero legal.right.right.left
    let pstar := PythSpinor.Phi (Int.ofNat Dstar) Astar Bstar Int.zero legal.right.right.right
    And (Eq p₂.num (Quaternion.scale (Int.ofNat 4) pstar.num))
      (And (Eq p₂.radius ((4 : Nat).mul pstar.radius))
        (And (PythSpinor.Equivalent p₂ pstar)
          (And (PythSpinor.Equivalent ((p₁.mul p₀.conj).mul p₀) p₁)
            (And (PythSpinor.Equivalent ((p₂.mul p₁.conj).mul p₁) p₂)
              (PythSpinor.Equivalent ((p₂.mul p₁.conj).mul (p₁.mul p₀.conj))
                (p₂.mul p₀.conj)))))) :=
  let r := Int.ofNat R
  let s := Int.ofNat S
  let t := Int.ofNat T
  let u := Int.ofNat U
  let D₁ := clearDen R S D
  let A₁ := clearCoord r s A B
  let B₁ := clearCoord r s B A
  let D₂ := clearDen T U D₁
  let A₂ := clearCoord t u A₁ B₁
  let B₂ := clearCoord t u B₁ A₁
  let Dstar := clearDen (T.mul R) (U.mul S) D
  let Astar := clearCoord (Int.ofNat (T.mul R)) (Int.ofNat (U.mul S)) A B
  let Bstar := clearCoord (Int.ofNat (T.mul R)) (Int.ofNat (U.mul S)) B A
  let legal := cleared_inputs_nonzero R S T U D A B hR hS hT hU hD
  let p₀ := PythSpinor.Phi (Int.ofNat D) A B Int.zero legal.left
  let p₁ := PythSpinor.Phi (Int.ofNat D₁) A₁ B₁ Int.zero legal.right.left
  let p₂ := PythSpinor.Phi (Int.ofNat D₂) A₂ B₂ Int.zero legal.right.right.left
  let pstar := PythSpinor.Phi (Int.ofNat Dstar) Astar Bstar Int.zero legal.right.right.right
  have coordinates := two_step_coordinates R S T U D A B
  have first : Eq (Int.ofNat D₂) (Int.two.mul (Int.ofNat Dstar)) :=
    (congrArg Int.ofNat coordinates.left).trans (Int.ofNat_mul_ofNat 2 Dstar).symm
  have fields := phi_fields_from_double (Int.ofNat Dstar) Astar Bstar
    (Int.ofNat D₂) A₂ B₂ first coordinates.right.left coordinates.right.right
    legal.right.right.left legal.right.right.right
  And.intro fields.left (And.intro fields.right
    (And.intro (equivalent_four p₂ pstar fields.left fields.right)
      (And.intro (PythSpinor.triad_right_absorption p₁ p₀)
        (And.intro (PythSpinor.triad_right_absorption p₂ p₁)
          (PythSpinor.left_factor_cocycle p₀ p₁ p₂)))))

end OmegaChecks.Portable.RationalSpinorCauchyClearing

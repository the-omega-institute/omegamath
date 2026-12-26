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
Omega original.

The homogeneous Cayley lift reaches every rational unit quaternion. Away from the south pole
its fibres are the rational rays, and the whole equator maps to the south pole.
-/

noncomputable section

@[expose] public section

namespace Omega.PythSpinor

open Quaternion Ternion

/-- The preimage `(r + w, x, y, z)` of the spinor `(w, x, y, z; r)`. -/
def polarShift (u : PythSpinor) : Quaternion :=
  ⟨(Int.ofNat u.radius).add u.num.w, u.num.x, u.num.y, u.num.z⟩

private theorem cast_radius_ne_zero (p : PythSpinor) : Not (Eq (Int.ofNat p.radius) Int.zero) :=
  Int.ofNat_succ_ne_zero p.radiusPred

private theorem lift_radius_cast (q : Quaternion) :
    Eq (Int.ofNat (liftRadius q.w q.x q.y q.z)) ((Int.square q.w).add
      ((Int.square q.x).add ((Int.square q.y).add (Int.square q.z)))) :=
  Eq.map₂ Int.add Int.natAbs_mul_self
    (Eq.map₂ Int.add Int.natAbs_mul_self
      (Eq.map₂ Int.add Int.natAbs_mul_self Int.natAbs_mul_self))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem imaginary_square (u : PythSpinor) :
    Eq ((Int.square u.num.x).add ((Int.square u.num.y).add (Int.square u.num.z)))
      ((Int.square (Int.ofNat u.radius)).sub (Int.square u.num.w)) :=
  let P := Polynomial.Coordinates.variables Nat.zero
  have norm : Eq (u.num.dot u.num) (Int.square (Int.ofNat u.radius)) :=
    u.num.normSq_cast.symm.trans (congrArg Int.ofNat u.normSq_eq)
  (((P.x.sq.add (P.y.sq.add P.z.sq)).sound ((P.dot P).sub P.w.sq)
    (.cons u.num.w (.cons u.num.x (.cons u.num.y (.cons u.num.z .nil)))) rfl)).trans
      (congrArg (fun n : Int => n.sub (Int.square u.num.w)) norm)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem polar_identities (r w x : Int) :
    let a := r.add w
    let s := (Int.square r).sub (Int.square w)
    And (Eq (r.mul ((Int.square a).sub s)) (((Int.square a).add s).mul w))
      (Eq (r.mul ((Int.two.mul a).mul x)) (((Int.square a).add s).mul x)) :=
  let R := Polynomial.Expr.var Nat.zero
  let W := Polynomial.Expr.var Nat.zero.succ
  let X := Polynomial.Expr.var Nat.zero.succ.succ
  let a := R.add W
  let s := R.sq.sub W.sq
  let v := Polynomial.Values.cons r (.cons w (.cons x .nil))
  And.intro ((R.mul (a.sq.sub s)).sound ((a.sq.add s).mul W) v rfl)
    ((R.mul ((Polynomial.Expr.one.double.mul a).mul X)).sound ((a.sq.add s).mul X) v rfl)

/-- Away from the south pole, the Cayley lift of `(r + w, x, y, z)` is the spinor itself. -/
theorem phi_polarShift (u : PythSpinor)
    (h : Not (Eq ((Int.ofNat u.radius).add u.num.w) Int.zero)) :
    Equivalent
      (Phi u.polarShift.w u.polarShift.x u.polarShift.y u.polarShift.z (fun e => h e.left)) u :=
  let q := u.polarShift
  let r := Int.ofNat u.radius
  let s := (Int.square r).sub (Int.square u.num.w)
  let f := fun t : Int => (Int.square q.w).add t
  have coords := phi_coordinates q.w q.x q.y q.z (fun e => h e.left)
  have hs := imaginary_square u
  have rad : Eq (Int.ofNat (liftRadius q.w q.x q.y q.z)) (f s) :=
    (lift_radius_cast q).trans (congrArg f hs)
  let entry := fun x : Int => ((polar_identities r u.num.w x).right.trans
    (congrArg (fun n : Int => n.mul x) rad.symm)
      : Eq (r.mul ((Int.two.mul q.w).mul x)) ((Int.ofNat (liftRadius q.w q.x q.y q.z)).mul x))
  have main : Eq (scale r (liftNum q.w q.x q.y q.z))
      (scale (Int.ofNat (liftRadius q.w q.x q.y q.z)) u.num) :=
    Quaternion.ext
      ((congrArg (fun t : Int => r.mul ((Int.square q.w).sub t)) hs).trans
        ((polar_identities r u.num.w Int.zero).left.trans
          (congrArg (fun n : Int => n.mul u.num.w) rad.symm)))
      (entry u.num.x) (entry u.num.y) (entry u.num.z)
  (congrArg (scale r) coords.left).trans (main.trans
    (congrArg (fun n : Nat => scale (Int.ofNat n) u.num) coords.right.symm))

private theorem square_zero {a : Int} (h : Eq (Int.square a) Int.zero) : Eq a Int.zero :=
  (Int.mul_eq_zero.mp h).elim (fun h => h) (fun h => h)

/-- A spinor whose scalar coordinate is minus the radius is the south pole. -/
theorem equivalent_antipode_of_polar (u : PythSpinor)
    (h : Eq ((Int.ofNat u.radius).add u.num.w) Int.zero) : Equivalent u antipode :=
  let r := Int.ofNat u.radius
  have hw : Eq u.num.w r.neg := (Int.neg_eq_of_add_eq_zero h).symm
  have total : Eq ((Int.square u.num.x).add ((Int.square u.num.y).add (Int.square u.num.z)))
      Int.zero :=
    (imaginary_square u).trans (Int.sub_eq_zero.mpr
      ((Int.neg_mul_neg r r).symm.trans (congrArg Int.square hw.symm)))
  have parts := Nat.eq_zero_of_add_eq_zero (Int.ofNat_inj.mp
    ((Eq.map₂ Int.add Int.natAbs_mul_self (Eq.map₂ Int.add Int.natAbs_mul_self
      Int.natAbs_mul_self) : Eq (Int.ofNat ((u.num.x.natAbs.mul u.num.x.natAbs).add
        ((u.num.y.natAbs.mul u.num.y.natAbs).add (u.num.z.natAbs.mul u.num.z.natAbs)))) _).trans
          total))
  have hx : Eq u.num.x Int.zero := square_zero
    (Int.natAbs_mul_self.symm.trans (congrArg Int.ofNat parts.left))
  have hyz := Nat.eq_zero_of_add_eq_zero parts.right
  have hy : Eq u.num.y Int.zero := square_zero
    (Int.natAbs_mul_self.symm.trans (congrArg Int.ofNat hyz.left))
  have hz : Eq u.num.z Int.zero := square_zero
    (Int.natAbs_mul_self.symm.trans (congrArg Int.ofNat hyz.right))
  let entry := fun (a : Int) (e : Eq a Int.zero) =>
    ((Int.one_mul a).trans (e.trans (Int.mul_zero r).symm) : Eq (Int.one.mul a) (r.mul Int.zero))
  Quaternion.ext (a := scale Int.one u.num) (b := scale r (scalar Int.one.neg))
    ((Int.one_mul u.num.w).trans (hw.trans
      ((congrArg Int.neg (Int.mul_one r)).symm.trans (Int.mul_neg r Int.one).symm)))
    (entry u.num.x hx) (entry u.num.y hy) (entry u.num.z hz)

private theorem equivalent_refl (u : PythSpinor) : Equivalent u u :=
  Eq.refl (scale (Int.ofNat u.radius) u.num)

private theorem equivalent_symm {u v : PythSpinor} (h : Equivalent u v) : Equivalent v u :=
  Eq.symm h

private theorem equivalent_trans {u v t : PythSpinor} (h : Equivalent u v)
    (g : Equivalent v t) : Equivalent u t :=
  let r := Int.ofNat u.radius
  let s := Int.ofNat v.radius
  let k := Int.ofNat t.radius
  let swap := fun (a b : Int) (q : Quaternion) => ((scale_mul q a b).trans
    ((congrArg (fun n : Int => scale n q) (Int.mul_comm a b)).trans (scale_mul q b a).symm)
      : Eq (scale a (scale b q)) (scale b (scale a q)))
  have h' : Eq (scale s u.num) (scale r v.num) := h
  have g' : Eq (scale k v.num) (scale s t.num) := g
  scale_cancel (cast_radius_ne_zero v) ((swap s k u.num).trans ((congrArg (scale k) h').trans
    ((swap k r v.num).trans ((congrArg (scale r) g').trans (swap r s t.num)))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- In homogeneous coordinates the shift inverts the lift, up to the factor `2 a`. -/
private theorem polarShift_phi (q : Quaternion) (h : q.Nonzero) :
    Eq (Phi q.w q.x q.y q.z h).polarShift (scale (Int.two.mul q.w) q) :=
  let P := Polynomial.Coordinates.variables Nat.zero
  let s := P.x.sq.add (P.y.sq.add P.z.sq)
  have coords := phi_coordinates q.w q.x q.y q.z h
  have rad := (congrArg Int.ofNat coords.right).trans (lift_radius_cast q)
  have hx := congrArg Quaternion.x coords.left
  have hy := congrArg Quaternion.y coords.left
  have hz := congrArg Quaternion.z coords.left
  Quaternion.ext
    ((Eq.map₂ Int.add rad (congrArg Quaternion.w coords.left)).trans
      (((P.w.sq.add s).add (P.w.sq.sub s)).sound
        ((Polynomial.Expr.one.double.mul P.w).mul P.w)
        (.cons q.w (.cons q.x (.cons q.y (.cons q.z .nil)))) rfl))
    hx hy hz

private theorem double_ne_zero {a : Int} (h : Not (Eq a Int.zero)) :
    Not (Eq (Int.two.mul a) Int.zero) :=
  Int.mul_ne_zero (Int.ofNat_succ_ne_zero Nat.zero.succ) h

/-- Every nonzero input with vanishing first coordinate is lifted to the south pole. -/
theorem phi_equator (q : Quaternion) (h : q.Nonzero) (hw : Eq q.w Int.zero) :
    Equivalent (Phi q.w q.x q.y q.z h) antipode :=
  equivalent_antipode_of_polar (Phi q.w q.x q.y q.z h)
    ((congrArg Quaternion.w (polarShift_phi q h)).trans
      ((congrArg (Int.two.mul q.w).mul hw).trans (Int.mul_zero (Int.two.mul q.w))))

/-- The homogeneous Cayley lift is surjective: every rational unit quaternion is reached, from
`(r + w, x, y, z)` when `r + w` is nonzero and from `(0, 1, 0, 0)` at the south pole. -/
theorem phi_surjective (u : PythSpinor) :
    Exists (fun q : Quaternion => Exists (fun h : q.Nonzero =>
      And (Equivalent (Phi q.w q.x q.y q.z h) u)
        (Or (And (Not (Eq ((Int.ofNat u.radius).add u.num.w) Int.zero)) (Eq q u.polarShift))
          (And (Equivalent u antipode)
            (Eq q ⟨Int.zero, Int.one, Int.zero, Int.zero⟩))))) :=
  (Int.eq_zero_or_ne_zero ((Int.ofNat u.radius).add u.num.w)).elim
    (fun h =>
      let q := Quaternion.mk Int.zero Int.one Int.zero Int.zero
      have hq : q.Nonzero := fun e => int_one_ne_zero e.right.left
      have south := equivalent_antipode_of_polar u h
      Exists.intro q (Exists.intro hq (And.intro
        (equivalent_trans (phi_equator q hq rfl) (equivalent_symm south))
        (Or.inr (And.intro south rfl)))))
    (fun h => Exists.intro u.polarShift (Exists.intro (fun e => h e.left)
      (And.intro (phi_polarShift u h) (Or.inl (And.intro h rfl)))))

private theorem polarShift_equivalent {u v : PythSpinor} (h : Equivalent u v) :
    Eq (scale (Int.ofNat v.radius) u.polarShift) (scale (Int.ofNat u.radius) v.polarShift) :=
  let r := Int.ofNat u.radius
  let s := Int.ofNat v.radius
  have hx := congrArg Quaternion.x h
  have hy := congrArg Quaternion.y h
  have hz := congrArg Quaternion.z h
  Quaternion.ext
    ((Int.mul_add s r u.num.w).trans ((Eq.map₂ Int.add (Int.mul_comm s r)
      (congrArg Quaternion.w h)).trans (Int.mul_add r s v.num.w).symm))
    hx hy hz

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The Cayley lift does not change when its input is multiplied by a nonzero integer. -/
theorem phi_scale (k : Int) (q : Quaternion) (h : q.Nonzero) (hk : (scale k q).Nonzero) :
    Equivalent (Phi (scale k q).w (scale k q).x (scale k q).y (scale k q).z hk)
      (Phi q.w q.x q.y q.z h) :=
  let K := Polynomial.Expr.var Nat.zero
  let P := Polynomial.Coordinates.variables Nat.zero.succ
  let lift := fun p : Polynomial.Coordinates =>
    let s := p.x.sq.add (p.y.sq.add p.z.sq)
    let t := Polynomial.Expr.one.double.mul p.w
    Polynomial.Coordinates.mk (p.w.sq.sub s) (t.mul p.x) (t.mul p.y) (t.mul p.z)
  let radius := fun p : Polynomial.Coordinates => p.w.sq.add (p.x.sq.add (p.y.sq.add p.z.sq))
  let values := Polynomial.Values.cons k (.cons q.w (.cons q.x (.cons q.y (.cons q.z .nil))))
  let L := (lift (P.scale K)).scale (radius P)
  let R := (lift P).scale (radius (P.scale K))
  have outer := phi_coordinates (scale k q).w (scale k q).x (scale k q).y (scale k q).z hk
  have inner := phi_coordinates q.w q.x q.y q.z h
  have outerRadius := (congrArg Int.ofNat outer.right).trans (lift_radius_cast (scale k q))
  have innerRadius := (congrArg Int.ofNat inner.right).trans (lift_radius_cast q)
  (Eq.map₂ scale innerRadius outer.left).trans
    ((Quaternion.ext (L.w.sound R.w values rfl) (L.x.sound R.x values rfl)
      (L.y.sound R.y values rfl) (L.z.sound R.z values rfl)).trans
        (Eq.map₂ scale outerRadius inner.left).symm)

private theorem phi_of_eq {p q : Quaternion} (e : Eq p q) (hp : p.Nonzero) (hq : q.Nonzero) :
    Equivalent (Phi p.w p.x p.y p.z hp) (Phi q.w q.x q.y q.z hq) :=
  let P := fun t : Quaternion => ∀ ht : t.Nonzero,
    Equivalent (Phi p.w p.x p.y p.z hp) (Phi t.w t.x t.y t.z ht)
  have base : P p := fun _ => equivalent_refl (Phi p.w p.x p.y p.z hp)
  (Eq.subst (motive := P) e base) hq

/-- Two nonzero inputs have the same Cayley lift exactly when they lie on one rational ray or
both have vanishing first coordinate. -/
theorem phi_equivalent_iff (p q : Quaternion) (hp : p.Nonzero) (hq : q.Nonzero) :
    Iff (Equivalent (Phi p.w p.x p.y p.z hp) (Phi q.w q.x q.y q.z hq))
      (Or (RayEquiv p q) (And (Eq p.w Int.zero) (Eq q.w Int.zero))) :=
  let u := Phi p.w p.x p.y p.z hp
  let v := Phi q.w q.x q.y q.z hq
  let r := Int.ofNat u.radius
  let s := Int.ofNat v.radius
  let a := Int.two.mul p.w
  let b := Int.two.mul q.w
  have hr := cast_radius_ne_zero u
  have hs := cast_radius_ne_zero v
  have left : Eq (scale s u.polarShift) (scale (s.mul a) p) :=
    (congrArg (scale s) (polarShift_phi p hp)).trans (scale_mul p s a)
  have right : Eq (scale r v.polarShift) (scale (r.mul b) q) :=
    (congrArg (scale r) (polarShift_phi q hq)).trans (scale_mul q r b)
  let zero := fun (t : Int) (h : Eq t Int.zero) (k : Int) (e : Quaternion) =>
    ((congrArg (fun n : Int => scale (k.mul (Int.two.mul n)) e) h).trans
      ((congrArg (fun n : Int => scale (k.mul n) e) (Int.mul_zero Int.two)).trans
        ((congrArg (fun n : Int => scale n e) (Int.mul_zero k)).trans (Quaternion.ext
          (a := scale Int.zero e) (b := Quaternion.zero) (Int.zero_mul e.w) (Int.zero_mul e.x)
          (Int.zero_mul e.y) (Int.zero_mul e.z)))) : Eq (scale (k.mul (Int.two.mul t)) e)
            Quaternion.zero)
  let vanish := fun (t k : Int) (e : Quaternion) (hk : Not (Eq k Int.zero)) (he : e.Nonzero)
      (h : Eq (scale (k.mul (Int.two.mul t)) e) Quaternion.zero) =>
    ((Int.eq_zero_or_ne_zero t).elim (fun h => h) (fun ht => False.elim
      ((nonzero_iff_ne_zero _).mp (nonzero_scale he (Int.mul_ne_zero hk (double_ne_zero ht))) h))
        : Eq t Int.zero)
  Iff.intro
    (fun h =>
      have e : Eq (scale (s.mul a) p) (scale (r.mul b) q) :=
        left.symm.trans ((polarShift_equivalent h).trans right)
      (Int.eq_zero_or_ne_zero p.w).elim
        (fun hw => Or.inr (And.intro hw (vanish q.w r q hr hq (e.symm.trans (zero p.w hw s p)))))
        (fun hw => Or.inl (RayEquiv.intro hp hq (s.mul a) (r.mul b)
          (Int.mul_ne_zero hs (double_ne_zero hw))
          (Int.mul_ne_zero hr (double_ne_zero
            (fun hz => hw (vanish p.w s p hs hp (e.trans (zero q.w hz r q)))))) e)))
    (fun h => h.elim
      (fun ray => ray.right.right.elim (fun k t => t.elim (fun l e =>
        have hk := nonzero_scale hp e.left
        have hl := nonzero_scale hq e.right.left
        equivalent_trans (equivalent_symm (phi_scale k p hp hk))
          (equivalent_trans (phi_of_eq e.right.right hk hl) (phi_scale l q hq hl)))))
      (fun w => equivalent_trans (phi_equator p hp w.left)
        (equivalent_symm (phi_equator q hq w.right))))

end Omega.PythSpinor

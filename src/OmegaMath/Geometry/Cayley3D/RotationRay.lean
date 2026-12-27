/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Geometry.Cayley3D.RotationQuaternion

/-!
Omega original.

Rational special orthogonal matrices correspond to rational rays of nonzero integer
quaternions. The rotations whose trace is minus one are the half-turns.
-/

noncomputable section

@[expose] public section

namespace Omega

open Quaternion.Polynomial

namespace RatMat3

/-- Special orthogonality does not depend on the stored numerator and denominator. -/
theorem SpecialOrthogonal.congr {a b : RatMat3} (e : Equiv a b) (h : b.SpecialOrthogonal) :
    a.SpecialOrthogonal :=
  let d := Int.ofNat a.den
  let k := Int.ofNat b.den
  let d3 := (d.mul d).mul d
  let k3 := (k.mul k).mul k
  have hk : Not (Eq k Int.zero) := den_ne_zero b
  have hb := Geometry.Cayley3D.isRotation_of_specialOrthogonal h
  have gram : Equiv (a.transpose.mul a) one :=
    equiv_trans (mul_congr (transpose_congr e) e) h.left
  have scaled : Eq (k3.mul a.num.det) (k3.mul d3) :=
    (Mat3.det_scale a.num k).symm.trans ((congrArg Mat3.det e).trans
      ((Mat3.det_scale b.num d).trans ((congrArg d3.mul hb.right).trans (Int.mul_comm d3 k3))))
  Geometry.Cayley3D.specialOrthogonal_of_isRotation (And.intro
    ((Mat3.scale_one (a.num.transpose.mul a.num)).symm.trans (gram.trans
      ((congrArg (fun n : Nat => Mat3.scale (Int.ofNat n) Mat3.one)
        (den_mul a.transpose a)).trans (Mat3.diagonal_eq_scale_one (d.mul d)).symm)))
    (Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (Int.mul_ne_zero hk hk) hk) scaled))

/-- Products of rational special orthogonal matrices are special orthogonal. -/
theorem SpecialOrthogonal.mul {a b : RatMat3} (h : a.SpecialOrthogonal)
    (g : b.SpecialOrthogonal) : (a.mul b).SpecialOrthogonal :=
  Geometry.Cayley3D.specialOrthogonal_of_isRotation (Eq.subst
    (motive := (a.num.mul b.num).IsRotation) (congrArg Int.ofNat (den_mul a b)).symm
    ((Geometry.Cayley3D.isRotation_of_specialOrthogonal h).mul
      (Geometry.Cayley3D.isRotation_of_specialOrthogonal g)))

theorem mul_assoc (a b c : RatMat3) : Eq ((a.mul b).mul c) (a.mul (b.mul c)) :=
  eq_of_num_den (Mat3.mul_assoc a.num b.num c.num)
    ((den_mul (a.mul b) c).trans ((congrArg (fun n : Nat => n.mul c.den) (den_mul a b)).trans
      ((Nat.mul_assoc a.den b.den c.den).trans
        ((congrArg a.den.mul (den_mul b c)).symm.trans (den_mul a (b.mul c)).symm))))

theorem mul_one (a : RatMat3) : Eq (a.mul one) a :=
  eq_of_num_den ((Mat3.mul_diagonal Int.one a.num).trans (Mat3.scale_one a.num))
    ((den_mul a one).trans (Nat.mul_one a.den))

end RatMat3

namespace Geometry.Cayley3D

/-- The rational half-turn `2 n nᵀ / N(n) - I` about a nonzero integer axis `n`. -/
def halfTurn (n : Vec3) : RatMat3 :=
  let s := n.dot3 n
  let twice := fun (a b : Int) => Int.two.mul (a.mul b)
  ⟨⟨⟨(twice n.x n.x).sub s, twice n.x n.y, twice n.x n.z⟩,
    ⟨twice n.y n.x, (twice n.y n.y).sub s, twice n.y n.z⟩,
    ⟨twice n.z n.x, twice n.z n.y, (twice n.z n.z).sub s⟩⟩, n.pure.normSq.pred⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The half-turn about `n` is the rotation of the pure quaternion `n`. -/
theorem halfTurn_eq_adjointMatrix (n : Vec3) : Eq (halfTurn n) (adjointMatrix n.pure) :=
  let x := Expr.var Nat.zero
  let y := Expr.var Nat.zero.succ
  let z := Expr.var Nat.zero.succ.succ
  let s := (x.mul x).add ((y.mul y).add (z.mul z))
  let twice := fun (a b : Expr) => Expr.one.double.mul (a.mul b)
  let H : ExprMat := ⟨⟨(twice x x).sub s, twice x y, twice x z⟩,
    ⟨twice y x, (twice y y).sub s, twice y z⟩, ⟨twice z x, twice z y, (twice z z).sub s⟩⟩
  Eq.map₂ RatMat3.mk (H.sound (ExprMat.adjoint ⟨.zero, x, y, z⟩) (.vector n .nil) rfl)
    (Eq.refl n.pure.normSq.pred)

private theorem ray_scalar_one (k : Int) (hk : Not (Eq k Int.zero)) :
    Ternion.RayEquiv (Quaternion.scalar k) Quaternion.one :=
  have e : Eq (Quaternion.scalar k) (Quaternion.scale k Quaternion.one) :=
    Quaternion.ext (Int.mul_one k).symm (Int.mul_zero k).symm (Int.mul_zero k).symm
      (Int.mul_zero k).symm
  Eq.subst (motive := fun q => Ternion.RayEquiv q Quaternion.one) e.symm
    (Ternion.ray_scale Quaternion.one (fun h => Ternion.int_one_ne_zero h.left) k hk)

theorem conj_nonzero {h : Quaternion} (hh : h.Nonzero) : h.conj.Nonzero :=
  Quaternion.nonzero_of_normSq_ne_zero
    (fun e => Quaternion.normSq_ne_zero hh ((Quaternion.normSq_conj h).symm.trans e))

/-- The rotation of the unit quaternion is the identity matrix. -/
theorem adjointMatrix_one : RatMat3.Equiv (adjointMatrix Quaternion.one) RatMat3.one := Omega.rfl

/-- The rotation of a nonzero quaternion times that of its conjugate is the identity. -/
theorem adjointMatrix_mul_conj (h : Quaternion) (hh : h.Nonzero) :
    RatMat3.Equiv ((adjointMatrix h).mul (adjointMatrix h.conj)) RatMat3.one :=
  RatMat3.equiv_trans (RatMat3.equiv_of_eq (adjointMatrix_mul h h.conj hh (conj_nonzero hh)).symm)
    (RatMat3.equiv_trans (RatMat3.equiv_of_eq (congrArg adjointMatrix h.mul_conj_eq_normSq))
      (RatMat3.equiv_trans (adjointMatrix_of_ray (ray_scalar_one (Int.ofNat h.normSq)
        (fun e => Quaternion.normSq_ne_zero hh (Int.ofNat_inj.mp e)))) adjointMatrix_one))

private theorem untwist {q h : Quaternion} (r : RatMat3) (hq : q.Nonzero) (hh : h.Nonzero)
    (e : RatMat3.Equiv (adjointMatrix q) (r.mul (adjointMatrix h))) :
    RatMat3.Equiv (adjointMatrix (q.mul h.conj)) r :=
  RatMat3.equiv_trans (RatMat3.equiv_of_eq (adjointMatrix_mul q h.conj hq (conj_nonzero hh)))
    (RatMat3.equiv_trans (RatMat3.mul_congr e (RatMat3.equiv_refl (adjointMatrix h.conj)))
      (RatMat3.equiv_trans
        (RatMat3.equiv_of_eq (RatMat3.mul_assoc r (adjointMatrix h) (adjointMatrix h.conj)))
        (RatMat3.equiv_trans
          (RatMat3.mul_congr (RatMat3.equiv_refl r) (adjointMatrix_mul_conj h hh))
          (RatMat3.equiv_of_eq (RatMat3.mul_one r)))))

private def unitI : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
private def unitJ : Quaternion := ⟨Int.zero, Int.zero, Int.one, Int.zero⟩
private def unitK : Quaternion := ⟨Int.zero, Int.zero, Int.zero, Int.one⟩

private def shifted (a : Mat3) (d : Int) (h : Quaternion) : Int :=
  d.add (a.mul (adjointMatrixNum h)).trace

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The four shifted traces add up to four times the denominator. -/
private theorem shifted_sum (a : Mat3) (d : Int) :
    Eq ((d.add a.trace).add ((shifted a d unitI).add
        ((shifted a d unitJ).add (shifted a d unitK))))
      (((Int.one.add Int.one).add (Int.one.add Int.one)).mul d) :=
  let D := Expr.var Nat.zero
  let A := ExprMat.variables Nat.zero.succ
  let trace := fun m : ExprMat => m.row1.x.add (m.row2.y.add m.row3.z)
  let part := fun q : Coordinates => D.add (trace (A.mul (ExprMat.adjoint q)))
  ((D.add (trace A)).add ((part ⟨.zero, .one, .zero, .zero⟩).add
    ((part ⟨.zero, .zero, .one, .zero⟩).add (part ⟨.zero, .zero, .zero, .one⟩)))).sound
      (Expr.one.double.double.mul D) (.cons d (.matrix a .nil)) rfl

private theorem of_shifted (r : RatMat3) (hr : r.SpecialOrthogonal) (h : Quaternion)
    (hh : h.Nonzero) (unit : Eq (adjointMatrix h).den Nat.one)
    (ht : Not (Eq (shifted r.num (Int.ofNat r.den) h) Int.zero)) :
    Exists (fun p : Quaternion => And p.Nonzero (RatMat3.Equiv (adjointMatrix p) r)) :=
  let s := r.mul (adjointMatrix h)
  let q := entryQuaternion s.num (Int.ofNat s.den)
  have den : Eq s.den r.den :=
    (RatMat3.den_mul r (adjointMatrix h)).trans ((congrArg r.den.mul unit).trans
      (Nat.mul_one r.den))
  have hs : Not (Eq ((Int.ofNat s.den).add s.num.trace) Int.zero) := fun e =>
    ht ((congrArg (fun n : Nat => (Int.ofNat n).add s.num.trace) den).symm.trans e)
  have hq : q.Nonzero := fun e => hs e.left
  Exists.intro (q.mul h.conj) (And.intro (Quaternion.nonzero_mul hq (conj_nonzero hh))
    (untwist r hq hh (adjointMatrix_entryQuaternion s
      (hr.mul (adjointMatrix_specialOrthogonal h hh)) hs)))

private theorem four_mul_ne_zero {d : Int} (hd : Not (Eq d Int.zero)) :
    Not (Eq (((Int.one.add Int.one).add (Int.one.add Int.one)).mul d) Int.zero) :=
  Int.mul_ne_zero (Int.ofNat_succ_ne_zero Nat.zero.succ.succ.succ) hd

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Every rational special orthogonal matrix is the rotation of a nonzero integer quaternion. -/
theorem exists_adjointMatrix_equiv (r : RatMat3) (hr : r.SpecialOrthogonal) :
    Exists (fun p : Quaternion => And p.Nonzero (RatMat3.Equiv (adjointMatrix p) r)) :=
  let d := Int.ofNat r.den
  let one_ne := Ternion.int_one_ne_zero
  (Int.eq_zero_or_ne_zero (d.add r.num.trace)).elim
    (fun h0 => (Int.eq_zero_or_ne_zero (shifted r.num d unitI)).elim
      (fun h1 => (Int.eq_zero_or_ne_zero (shifted r.num d unitJ)).elim
        (fun h2 => (Int.eq_zero_or_ne_zero (shifted r.num d unitK)).elim
          (fun h3 => False.elim (four_mul_ne_zero (RatMat3.den_ne_zero r)
            ((shifted_sum r.num d).symm.trans
              (Eq.map₂ Int.add h0 (Eq.map₂ Int.add h1 (Eq.map₂ Int.add h2 h3))))))
          (of_shifted r hr unitK (fun e => one_ne e.right.right.right) Omega.rfl))
        (of_shifted r hr unitJ (fun e => one_ne e.right.right.left) Omega.rfl))
      (of_shifted r hr unitI (fun e => one_ne e.right.left) Omega.rfl))
    (fun h => Exists.intro (entryQuaternion r.num d)
      (And.intro (fun e => h e.left) (adjointMatrix_entryQuaternion r hr h)))

/-- A rational matrix is special orthogonal exactly when it is the rotation of some nonzero
integer quaternion. -/
theorem specialOrthogonal_iff_exists_adjointMatrix (r : RatMat3) :
    Iff r.SpecialOrthogonal
      (Exists (fun p : Quaternion => And p.Nonzero (RatMat3.Equiv (adjointMatrix p) r))) :=
  Iff.intro (exists_adjointMatrix_equiv r) (fun h => h.elim (fun p e =>
    RatMat3.SpecialOrthogonal.congr (RatMat3.equiv_symm e.right)
      (adjointMatrix_specialOrthogonal p e.left)))

/-- A rational special orthogonal matrix belongs to exactly one rational ray. -/
theorem existsUnique_ray (r : RatMat3) (hr : r.SpecialOrthogonal) :
    Exists (fun p : Quaternion => And p.Nonzero (And (RatMat3.Equiv (adjointMatrix p) r)
      (∀ q : Quaternion, q.Nonzero →
        Iff (RatMat3.Equiv (adjointMatrix q) r) (Ternion.RayEquiv q p)))) :=
  (exists_adjointMatrix_equiv r hr).elim (fun p e => Exists.intro p
    (And.intro e.left (And.intro e.right (fun q hq => Iff.intro
      (fun g => (adjointMatrix_equiv_iff_ray q p hq e.left).mp
        (RatMat3.equiv_trans g (RatMat3.equiv_symm e.right)))
      (fun g => RatMat3.equiv_trans (adjointMatrix_of_ray g) e.right)))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Norm plus trace of the rotation numerator is four times the squared scalar part. -/
theorem normSq_add_trace (p : Quaternion) :
    Eq ((p.dot p).add (adjointMatrixNum p).trace)
      (((Int.one.add Int.one).add (Int.one.add Int.one)).mul (p.w.mul p.w)) :=
  let P := Coordinates.variables Nat.zero
  let A := ExprMat.adjoint P
  ((P.dot P).add (A.row1.x.add (A.row2.y.add A.row3.z))).sound
    (Expr.one.double.double.mul (P.w.mul P.w)) (.quaternion p .nil) rfl

/-- One plus the trace of a rational rotation vanishes exactly when the scalar part of its
quaternion vanishes. -/
theorem trace_eq_neg_one_iff (r : RatMat3) (p : Quaternion) (hp : p.Nonzero)
    (e : RatMat3.Equiv (adjointMatrix p) r) :
    Iff (Eq ((Int.ofNat r.den).add r.num.trace) Int.zero) (Eq p.w Int.zero) :=
  let d := Int.ofNat r.den
  let n := Int.ofNat p.normSq
  let k := (Int.one.add Int.one).add (Int.one.add Int.one)
  have hd : Not (Eq d Int.zero) := RatMat3.den_ne_zero r
  have hn : Not (Eq n Int.zero) := fun z => Quaternion.normSq_ne_zero hp (Int.ofNat_inj.mp z)
  have hk : Not (Eq k Int.zero) := Int.ofNat_succ_ne_zero Nat.zero.succ.succ.succ
  let pull := fun (c : Int) (a : Mat3) =>
    ((congrArg (c.mul a.row1.x).add (Int.mul_add c a.row2.y a.row3.z).symm).trans
      (Int.mul_add c a.row1.x (a.row2.y.add a.row3.z)).symm
      : Eq (Mat3.scale c a).trace (c.mul a.trace))
  have traces : Eq (d.mul (adjointMatrixNum p).trace) (n.mul r.num.trace) :=
    (pull d (adjointMatrixNum p)).symm.trans ((congrArg Mat3.trace e).trans
      ((pull (Int.ofNat (adjointMatrix p).den) r.num).trans
        (congrArg (fun m : Nat => (Int.ofNat m).mul r.num.trace) (adjointMatrix_den p hp))))
  have main : Eq (n.mul (d.add r.num.trace)) (d.mul (k.mul (p.w.mul p.w))) :=
    (Int.mul_add n d r.num.trace).trans ((Eq.map₂ Int.add (Int.mul_comm n d) traces.symm).trans
      ((Int.mul_add d n (adjointMatrixNum p).trace).symm.trans (congrArg d.mul
        ((congrArg (fun m : Int => m.add (adjointMatrixNum p).trace) p.normSq_cast).trans
          (normSq_add_trace p)))))
  Iff.intro
    (fun h =>
      have z : Eq (d.mul (k.mul (p.w.mul p.w))) Int.zero :=
        main.symm.trans ((congrArg n.mul h).trans (Int.mul_zero n))
      ((Int.eq_zero_or_ne_zero p.w).elim (fun h => h) (fun hw => False.elim
        (Int.mul_ne_zero hd (Int.mul_ne_zero hk (Int.mul_ne_zero hw hw)) z))))
    (fun h => (Int.eq_zero_or_ne_zero (d.add r.num.trace)).elim (fun h => h) (fun ht => False.elim
      (Int.mul_ne_zero hn ht (main.trans
        ((congrArg (fun w : Int => d.mul (k.mul (w.mul p.w))) h).trans
        ((congrArg (fun m : Int => d.mul (k.mul m)) (Int.zero_mul p.w)).trans
          ((congrArg d.mul (Int.mul_zero k)).trans (Int.mul_zero d))))))))

/-- The rational rotations of trace minus one are exactly the half-turns about nonzero integer
axes. -/
theorem trace_neg_one_iff_halfTurn (r : RatMat3) (hr : r.SpecialOrthogonal) :
    Iff (Eq ((Int.ofNat r.den).add r.num.trace) Int.zero)
      (Exists (fun n : Vec3 => And n.pure.Nonzero (RatMat3.Equiv r (halfTurn n)))) :=
  Iff.intro
    (fun h => (exists_adjointMatrix_equiv r hr).elim (fun p e =>
      have hw : Eq p.w Int.zero := (trace_eq_neg_one_iff r p e.left e.right).mp h
      have hp : Eq p (Vec3.imaginary p).pure := Quaternion.ext hw rfl rfl rfl
      Exists.intro (Vec3.imaginary p) (And.intro
        (Eq.subst (motive := Quaternion.Nonzero) hp e.left)
        (RatMat3.equiv_trans (RatMat3.equiv_symm e.right) (RatMat3.equiv_of_eq
          ((congrArg adjointMatrix hp).trans
            (halfTurn_eq_adjointMatrix (Vec3.imaginary p)).symm))))))
    (fun h => h.elim (fun n e => (trace_eq_neg_one_iff r n.pure e.left
      (RatMat3.equiv_symm (RatMat3.equiv_trans e.right
        (RatMat3.equiv_of_eq (halfTurn_eq_adjointMatrix n))))).mpr rfl))

/-- The first vector, unless the integer is zero. -/
def pick (a : Int) (u v : Vec3) : Vec3 :=
  Int.rec (motive := fun _ => Vec3)
    (fun n => Nat.rec (motive := fun _ => Vec3) v (fun _ _ => u) n) (fun _ => u) a

/-- A property of the chosen vector follows from the two cases of the test. -/
private theorem pick_cases (C : Vec3 → Prop) (a : Int) (u v : Vec3)
    (hu : Not (Eq a Int.zero) → C u) (hv : Eq a Int.zero → C v) : C (pick a u v) :=
  (Int.rec (motive := fun a => (Not (Eq a Int.zero) → C u) → (Eq a Int.zero → C v) →
      C (pick a u v))
    (fun n => Nat.rec (motive := fun n => (Not (Eq (Int.ofNat n) Int.zero) → C u) →
        (Eq (Int.ofNat n) Int.zero → C v) → C (pick (Int.ofNat n) u v))
      (fun _ hv => hv rfl) (fun n _ hu _ => hu (Int.ofNat_succ_ne_zero n)) n)
    (fun _ hu _ => hu (fun e => Int.noConfusion e)) a) hu hv

/-- The first row of the numerator of `R + I`. -/
def shiftedRow1 (r : RatMat3) : Vec3 :=
  ⟨r.num.row1.x.add (Int.ofNat r.den), r.num.row1.y, r.num.row1.z⟩

/-- The second row of the numerator of `R + I`. -/
def shiftedRow2 (r : RatMat3) : Vec3 :=
  ⟨r.num.row2.x, r.num.row2.y.add (Int.ofNat r.den), r.num.row2.z⟩

/-- The third row of the numerator of `R + I`. -/
def shiftedRow3 (r : RatMat3) : Vec3 :=
  ⟨r.num.row3.x, r.num.row3.y, r.num.row3.z.add (Int.ofNat r.den)⟩

/-- An integer axis of a half-turn: a row of `R + I` with a nonzero diagonal entry. -/
def halfTurnAxis (r : RatMat3) : Vec3 :=
  pick (shiftedRow1 r).x (shiftedRow1 r)
    (pick (shiftedRow2 r).y (shiftedRow2 r) (shiftedRow3 r))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem entry_off (d a b : Int) :
    Eq (d.mul (Int.two.mul (a.mul b))) ((Int.two.mul (d.mul a)).mul b) :=
  let D := Expr.var Nat.zero
  let A := Expr.var Nat.zero.succ
  let B := Expr.var Nat.zero.succ.succ
  (D.mul (Expr.one.double.mul (A.mul B))).sound ((Expr.one.double.mul (D.mul A)).mul B)
    (.cons d (.cons a (.cons b .nil))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem entry_diagonal (d a s : Int) :
    Eq ((d.mul ((Int.two.mul (a.mul a)).sub s)).add (s.mul d))
      ((Int.two.mul (d.mul a)).mul a) :=
  let D := Expr.var Nat.zero
  let A := Expr.var Nat.zero.succ
  let S := Expr.var Nat.zero.succ.succ
  ((D.mul ((Expr.one.double.mul (A.mul A)).sub S)).add (S.mul D)).sound
    ((Expr.one.double.mul (D.mul A)).mul A) (.cons d (.cons a (.cons s .nil))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem diagonal_sum (a b c d : Int) :
    Eq ((a.add d).add ((b.add d).add (c.add d)))
      ((d.add (a.add (b.add c))).add (Int.two.mul d)) :=
  let A := Expr.var Nat.zero
  let B := Expr.var Nat.zero.succ
  let C := Expr.var Nat.zero.succ.succ
  let D := Expr.var Nat.zero.succ.succ.succ
  ((A.add D).add ((B.add D).add (C.add D))).sound
    ((D.add (A.add (B.add C))).add (Expr.one.double.mul D))
    (.cons a (.cons b (.cons c (.cons d .nil)))) rfl

/-- When the trace is minus one, the three diagonal entries of `R + I` do not all vanish. -/
private theorem shifted_rows_ne_zero (r : RatMat3)
    (h : Eq ((Int.ofNat r.den).add r.num.trace) Int.zero)
    (z1 : Eq (shiftedRow1 r).x Int.zero) (z2 : Eq (shiftedRow2 r).y Int.zero) :
    Not (Eq (shiftedRow3 r).z Int.zero) := fun z3 =>
  let d := Int.ofNat r.den
  have total := diagonal_sum r.num.row1.x r.num.row2.y r.num.row3.z d
  have zero := (Eq.map₂ Int.add z1 (Eq.map₂ Int.add z2 z3)).symm.trans total
  Int.mul_ne_zero (Int.ofNat_succ_ne_zero Nat.zero.succ) (RatMat3.den_ne_zero r)
    ((Int.zero_add (Int.two.mul d)).symm.trans
      ((congrArg (fun t : Int => t.add (Int.two.mul d)) h).symm.trans zero.symm))

private theorem halfTurn_of_multiple {r : RatMat3} {n v : Vec3} (hn : n.pure.Nonzero)
    (e : RatMat3.Equiv r (halfTurn n)) (hv : v.pure.Nonzero) (s k : Int)
    (hs : Not (Eq s Int.zero)) (h : Eq (Vec3.scale s v) (Vec3.scale k n)) :
    RatMat3.Equiv r (halfTurn v) :=
  have hk : Not (Eq k Int.zero) := fun z =>
    let zero := fun (a b : Int) (g : Eq (s.mul a) (k.mul b)) =>
      ((Int.eq_zero_or_ne_zero a).elim (fun h => h) (fun ha => False.elim
        (Int.mul_ne_zero hs ha (g.trans ((congrArg (fun t : Int => t.mul b) z).trans
          (Int.zero_mul b))))) : Eq a Int.zero)
    hv (And.intro rfl (And.intro (zero v.x n.x (congrArg Vec3.x h)) (And.intro
      (zero v.y n.y (congrArg Vec3.y h)) (zero v.z n.z (congrArg Vec3.z h)))))
  have ray : Ternion.RayEquiv n.pure v.pure := Ternion.RayEquiv.intro hn hv k s hk hs
    (Quaternion.ext ((Int.mul_zero k).trans (Int.mul_zero s).symm) (congrArg Vec3.x h).symm
      (congrArg Vec3.y h).symm (congrArg Vec3.z h).symm)
  RatMat3.equiv_trans e (RatMat3.equiv_trans (RatMat3.equiv_of_eq (halfTurn_eq_adjointMatrix n))
    (RatMat3.equiv_trans (adjointMatrix_of_ray ray)
      (RatMat3.equiv_of_eq (halfTurn_eq_adjointMatrix v).symm)))

/-- A rational rotation of trace minus one is the half-turn about the nonzero integer axis read
off from a row of `R + I`. -/
theorem halfTurnAxis_spec (r : RatMat3) (hr : r.SpecialOrthogonal)
    (h : Eq ((Int.ofNat r.den).add r.num.trace) Int.zero) :
    And (halfTurnAxis r).pure.Nonzero (RatMat3.Equiv r (halfTurn (halfTurnAxis r))) :=
  ((trace_neg_one_iff_halfTurn r hr).mp h).elim (fun n e =>
    let d := Int.ofNat r.den
    let s := n.dot3 n
    let k := fun a : Int => Int.two.mul (d.mul a)
    let C := fun v : Vec3 => And v.pure.Nonzero (RatMat3.Equiv r (halfTurn v))
    have norm : Eq (Int.ofNat (halfTurn n).den) s :=
      (congrArg Int.ofNat (adjointDen_eq n.pure e.left)).trans
        (n.pure.normSq_cast.trans (Vec3.dot_pure n n))
    have hs : Not (Eq s Int.zero) := fun z =>
      RatMat3.den_ne_zero (halfTurn n) (norm.trans z)
    have m : Eq (Mat3.scale s r.num) (Mat3.scale d (halfTurn n).num) :=
      (congrArg (fun t : Int => Mat3.scale t r.num) norm).symm.trans e.right
    let diagonal := fun (a b : Int) (g : Eq (s.mul b) (d.mul ((Int.two.mul (a.mul a)).sub s))) =>
      ((Int.mul_add s b d).trans ((congrArg (fun t : Int => t.add (s.mul d)) g).trans
        (entry_diagonal d a s)) : Eq (s.mul (b.add d)) ((k a).mul a))
    let off := fun (a b c : Int) (g : Eq (s.mul c) (d.mul (Int.two.mul (a.mul b)))) =>
      (g.trans (entry_off d a b) : Eq (s.mul c) ((k a).mul b))
    have m1 := congrArg Mat3.row1 m
    have m2 := congrArg Mat3.row2 m
    have m3 := congrArg Mat3.row3 m
    let use := fun (v : Vec3) (a : Int) (hv : v.pure.Nonzero)
        (g : Eq (Vec3.scale s v) (Vec3.scale (k a) n)) =>
      (And.intro hv (halfTurn_of_multiple e.left e.right hv s (k a) hs g) : C v)
    pick_cases C (shiftedRow1 r).x _ _
      (fun h1 => use (shiftedRow1 r) n.x (fun z => h1 z.right.left)
        (Vec3.ext (diagonal n.x _ (congrArg Vec3.x m1)) (off n.x n.y _ (congrArg Vec3.y m1))
          (off n.x n.z _ (congrArg Vec3.z m1))))
      (fun z1 => pick_cases C (shiftedRow2 r).y _ _
        (fun h2 => use (shiftedRow2 r) n.y (fun z => h2 z.right.right.left)
          (Vec3.ext (off n.y n.x _ (congrArg Vec3.x m2)) (diagonal n.y _ (congrArg Vec3.y m2))
            (off n.y n.z _ (congrArg Vec3.z m2))))
        (fun z2 => use (shiftedRow3 r) n.z
          (fun z => shifted_rows_ne_zero r h z1 z2 z.right.right.right)
          (Vec3.ext (off n.z n.x _ (congrArg Vec3.x m3)) (off n.z n.y _ (congrArg Vec3.y m3))
            (diagonal n.z _ (congrArg Vec3.z m3))))))

end Geometry.Cayley3D
end Omega

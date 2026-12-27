/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Ternion.Heap.Spinor
import OmegaMath.Arithmetic.Euclidean.Division
import OmegaMath.Geometry.Cayley3D.MatrixPolynomial

/-!
Omega original.

The signed spinor kernel under two-sided multiplication by rational unit quaternions. Every
two-sided multiplication preserves the kernel. The converse holds over the real unit quaternions
and fails over the rational ones: a descent modulo three gives an explicit pair of point pairs
with equal kernel that no rational two-sided multiplication connects.
-/

noncomputable section

@[expose] public section

namespace Omega.PythSpinor

open Quaternion Ternion

private theorem radius_mul (p q : PythSpinor) : Eq (p.mul q).radius (p.radius.mul q.radius) :=
  Int.ofNat_inj.mp (IntRatio.denominator_mul p.radiusPred q.radiusPred)

private theorem cast_radius_ne_zero (p : PythSpinor) : Not (Eq (Int.ofNat p.radius) Int.zero) :=
  Int.ofNat_succ_ne_zero p.radiusPred

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Multiplication on the right by any quaternion scales the dot product by its squared norm. -/
theorem dot_mul_right (x y q : Quaternion) :
    Eq ((x.mul q).dot (y.mul q)) ((x.dot y).mul (q.dot q)) :=
  let X := Polynomial.Coordinates.variables Nat.zero
  let Y := Polynomial.Coordinates.variables Nat.zero.succ.succ.succ.succ
  let Q := Polynomial.Coordinates.variables
    Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ
  ((X.mul Q).dot (Y.mul Q)).sound ((X.dot Y).mul (Q.dot Q))
    (.quaternion x (.quaternion y (.quaternion q .nil))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Multiplication on the left by any quaternion scales the dot product by its squared norm. -/
theorem dot_mul_left (p x y : Quaternion) :
    Eq ((p.mul x).dot (p.mul y)) ((x.dot y).mul (p.dot p)) :=
  let P := Polynomial.Coordinates.variables Nat.zero
  let X := Polynomial.Coordinates.variables Nat.zero.succ.succ.succ.succ
  let Y := Polynomial.Coordinates.variables
    Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ
  ((P.mul X).dot (P.mul Y)).sound ((X.dot Y).mul (P.dot P))
    (.quaternion p (.quaternion x (.quaternion y .nil))) rfl

private theorem radius_dot (q : PythSpinor) :
    Eq (q.num.dot q.num) (Int.ofNat (q.radius.mul q.radius)) :=
  q.num.normSq_cast.symm.trans (congrArg Int.ofNat q.normSq_eq)

private theorem kernel_scaled (x y : PythSpinor) (d : Int) (r c : Nat)
    (hd : Eq d ((x.num.dot y.num).mul (Int.ofNat (c.mul c))))
    (hr : Eq r ((x.radius.mul y.radius).mul (c.mul c))) (hc : Not (Eq c Nat.zero)) :
    IntRatio.Equivalent (IntRatio.value ((Int.ofNat r).add d) (r.mul Nat.zero.succ.succ))
      (kappa_spin x y) :=
  let m := x.radius.mul y.radius
  let k := c.mul c
  let t := (Int.ofNat m).add (x.num.dot y.num)
  let two := Nat.zero.succ.succ
  have top : Eq ((Int.ofNat r).add d) (t.mul (Int.ofNat k)) :=
    (Eq.map₂ Int.add (congrArg Int.ofNat hr) hd).trans
      (Int.add_mul (Int.ofNat m) (x.num.dot y.num) (Int.ofNat k)).symm
  have bottom : Eq (r.mul two) ((m.mul two).mul k) :=
    (congrArg (fun n : Nat => n.mul two) (hr.trans (Nat.mul_comm m k))).trans
      ((Nat.mul_assoc k m two).trans (Nat.mul_comm k (m.mul two)))
  Eq.subst (motive := fun f => IntRatio.Equivalent f (kappa_spin x y))
    (Eq.map₂ IntRatio.value top bottom).symm
    (IntRatio.value_scale_of_ne_zero t (m.mul two) k (nat_mul_ne_zero hc hc))

private theorem interchange (a b c : Nat) :
    Eq ((a.mul c).mul (b.mul c)) ((a.mul b).mul (c.mul c)) :=
  (Nat.mul_assoc a c (b.mul c)).trans ((congrArg a.mul ((Nat.mul_assoc c b c).symm.trans
    ((congrArg (fun n : Nat => n.mul c) (Nat.mul_comm c b)).trans (Nat.mul_assoc b c c)))).trans
      (Nat.mul_assoc a b (c.mul c)).symm)

/-- Right multiplication by a rational unit quaternion preserves the signed spinor kernel. -/
theorem kappa_spin_mul_right (x y q : PythSpinor) :
    IntRatio.Equivalent (kappa_spin (x.mul q) (y.mul q)) (kappa_spin x y) :=
  kernel_scaled x y ((x.num.mul q.num).dot (y.num.mul q.num))
    ((x.mul q).radius.mul (y.mul q).radius) q.radius
    ((dot_mul_right x.num y.num q.num).trans (congrArg (x.num.dot y.num).mul (radius_dot q)))
    ((Eq.map₂ Nat.mul (radius_mul x q) (radius_mul y q)).trans
      (interchange x.radius y.radius q.radius)) (Nat.succ_ne_zero q.radiusPred)

/-- Left multiplication by a rational unit quaternion preserves the signed spinor kernel. -/
theorem kappa_spin_mul_left (p x y : PythSpinor) :
    IntRatio.Equivalent (kappa_spin (p.mul x) (p.mul y)) (kappa_spin x y) :=
  kernel_scaled x y ((p.num.mul x.num).dot (p.num.mul y.num))
    ((p.mul x).radius.mul (p.mul y).radius) p.radius
    ((dot_mul_left p.num x.num y.num).trans (congrArg (x.num.dot y.num).mul (radius_dot p)))
    ((Eq.map₂ Nat.mul ((radius_mul p x).trans (Nat.mul_comm p.radius x.radius))
      ((radius_mul p y).trans (Nat.mul_comm p.radius y.radius))).trans
        (interchange x.radius y.radius p.radius)) (Nat.succ_ne_zero p.radiusPred)

/-- Every two-sided multiplication `x ↦ p x q` by rational unit quaternions preserves the signed
spinor kernel. -/
theorem kappa_spin_mul_mul (p q x y : PythSpinor) :
    IntRatio.Equivalent (kappa_spin ((p.mul x).mul q) ((p.mul y).mul q)) (kappa_spin x y) :=
  (kappa_spin_mul_right (p.mul x) (p.mul y) q).trans (kappa_spin_mul_left p x y)

private abbrev two : Nat := Nat.zero.succ.succ
private abbrev three : Nat := Nat.zero.succ.succ.succ

private theorem square_residue (a : Nat) :
    Or (And (Exists (fun q : Nat => Eq a (three.mul q)))
        (Exists (fun k : Nat => Eq (a.mul a) (three.mul k))))
      (Exists (fun k : Nat => Eq (a.mul a) ((three.mul k).add Nat.zero.succ))) :=
  let s := Arithmetic.divMod a three
  let q := s.quotient
  let r := s.remainder
  have spec := Arithmetic.divMod_spec a three (Nat.succ_le_succ (Nat.zero_le two))
  have expand : Eq (a.mul a) ((three.mul (q.mul (a.add r))).add (r.mul r)) :=
    (congrArg (fun n : Nat => n.mul a) spec.left).trans
      ((Nat.add_mul (three.mul q) r a).trans
        ((congrArg ((three.mul q).mul a).add ((congrArg r.mul spec.left).trans
          (Nat.mul_add r (three.mul q) r))).trans
          ((Nat.add_assoc ((three.mul q).mul a) (r.mul (three.mul q)) (r.mul r)).symm.trans
            (congrArg (fun n : Nat => n.add (r.mul r))
              ((congrArg ((three.mul q).mul a).add (Nat.mul_comm r (three.mul q))).trans
                ((Nat.mul_add (three.mul q) a r).symm.trans
                  (Nat.mul_assoc three q (a.add r))))))))
  let P := fun r : Nat => Nat.lt r three → Eq a ((three.mul q).add r) →
    Eq (a.mul a) ((three.mul (q.mul (a.add s.remainder))).add (r.mul r)) →
    Or (And (Exists (fun q : Nat => Eq a (three.mul q)))
        (Exists (fun k : Nat => Eq (a.mul a) (three.mul k))))
      (Exists (fun k : Nat => Eq (a.mul a) ((three.mul k).add Nat.zero.succ)))
  let k := q.mul (a.add s.remainder)
  (Nat.rec (motive := P)
    (fun _ e h => Or.inl (And.intro (Exists.intro q e) (Exists.intro k h)))
    (fun n _ => Nat.rec (motive := fun n => P n.succ)
      (fun _ _ h => Or.inr (Exists.intro k h))
      (fun n _ => Nat.rec (motive := fun n => P n.succ.succ)
        (fun _ _ h => Or.inr (Exists.intro k.succ h))
        (fun n _ g _ _ => False.elim (Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ
          (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ g))))) n) n) r)
    spec.right spec.left expand

private theorem residue_ne {a b r s : Nat} (h : Eq ((three.mul a).add r) ((three.mul b).add s))
    (hr : Nat.lt r three) (hs : Nat.lt s three) : Eq r s :=
  Arithmetic.divMod_remainder_unique h hr hs

private theorem four_terms (a b r s : Nat) :
    Eq (((three.mul a).add r).add ((three.mul b).add s))
      ((three.mul (a.add b)).add (r.add s)) :=
  (Nat.add_assoc (three.mul a) r ((three.mul b).add s)).trans
    ((congrArg (three.mul a).add ((Nat.add_assoc r (three.mul b) s).symm.trans
      ((congrArg (fun n : Nat => n.add s) (Nat.add_comm r (three.mul b))).trans
        (Nat.add_assoc (three.mul b) r s)))).trans
      ((Nat.add_assoc (three.mul a) (three.mul b) (r.add s)).symm.trans
        (congrArg (fun n : Nat => n.add (r.add s)) (Nat.mul_add three a b).symm)))

private theorem one_lt_three : Nat.lt Nat.zero.succ three :=
  Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
private theorem two_lt_three : Nat.lt two three := Nat.le_refl three
private theorem zero_lt_three : Nat.lt Nat.zero three := Nat.succ_le_succ (Nat.zero_le two)

/-- If three divides a sum of two squares, it divides both terms. -/
private theorem three_dvd_both (a b k : Nat) (h : Eq ((a.mul a).add (b.mul b)) (three.mul k)) :
    And (Exists (fun q : Nat => Eq a (three.mul q))) (Exists (fun q : Nat => Eq b (three.mul q))) :=
  (square_residue a).elim
    (fun ha => (square_residue b).elim (fun hb => And.intro ha.left hb.left)
      (fun hb => ha.right.elim (fun m hm => hb.elim (fun n hn => False.elim
        (Nat.succ_ne_zero Nat.zero (residue_ne (s := Nat.zero)
          ((four_terms m n Nat.zero Nat.zero.succ).symm.trans
            ((Eq.map₂ Nat.add hm hn).symm.trans h)) one_lt_three zero_lt_three))))))
    (fun ha => ha.elim (fun m hm => (square_residue b).elim
      (fun hb => hb.right.elim (fun n hn => False.elim
        (Nat.succ_ne_zero Nat.zero (residue_ne (s := Nat.zero)
          ((four_terms m n Nat.zero.succ Nat.zero).symm.trans
            ((Eq.map₂ Nat.add hm hn).symm.trans h)) one_lt_three zero_lt_three))))
      (fun hb => hb.elim (fun n hn => False.elim
        (Nat.succ_ne_zero Nat.zero.succ (residue_ne (s := Nat.zero)
          ((four_terms m n Nat.zero.succ Nat.zero.succ).symm.trans
            ((Eq.map₂ Nat.add hm hn).symm.trans h)) two_lt_three zero_lt_three))))))

private theorem two_mul (n : Nat) : Eq (two.mul n) (n.add n) :=
  (Nat.succ_mul Nat.zero.succ n).trans (congrArg (fun m : Nat => m.add n) (Nat.one_mul n))

private theorem three_dvd_of_double_square (r k : Nat) (h : Eq (three.mul k) (two.mul (r.mul r))) :
    Exists (fun q : Nat => Eq r (three.mul q)) :=
  (three_dvd_both r r k ((two_mul (r.mul r)).symm.trans h.symm)).left

private theorem square_three (q : Nat) :
    Eq ((three.mul q).mul (three.mul q)) (three.mul (three.mul (q.mul q))) :=
  (Nat.mul_assoc three q (three.mul q)).trans (congrArg three.mul
    ((Nat.mul_comm q (three.mul q)).trans (Nat.mul_assoc three q q)))

private theorem three_cancel {a b : Nat} (h : Eq (three.mul a) (three.mul b)) : Eq a b :=
  Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left (Int.ofNat_succ_ne_zero two)
    (congrArg Int.ofNat h))

private theorem swap_two_three (n : Nat) : Eq (two.mul (three.mul n)) (three.mul (two.mul n)) :=
  (Nat.mul_assoc two three n).symm.trans (Nat.mul_assoc three two n)

private theorem lt_triple {q : Nat} (h : Not (Eq q Nat.zero)) : Nat.lt q (three.mul q) :=
  Eq.subst (motive := Nat.lt q)
    ((Nat.add_comm q (two.mul q)).trans (Nat.succ_mul two q).symm)
    (Eq.subst (motive := fun k => Nat.lt k (q.add (two.mul q))) (Nat.add_zero q)
      (Arithmetic.add_lt_add_left (Arithmetic.mul_pos (Nat.succ_le_succ (Nat.zero_le _))
        (Arithmetic.pos_of_ne_zero h)) q))

private theorem descent (r : Nat) : Not (Eq r Nat.zero) → ∀ a b : Nat,
    Not (Eq (three.mul ((a.mul a).add (b.mul b))) (two.mul (r.mul r))) :=
  Arithmetic.strongInduction (P := fun r => Not (Eq r Nat.zero) → ∀ a b : Nat,
      Not (Eq (three.mul ((a.mul a).add (b.mul b))) (two.mul (r.mul r))))
    (fun r smaller hr a b h =>
      (three_dvd_of_double_square r ((a.mul a).add (b.mul b)) h).elim (fun q hq =>
        have first : Eq ((a.mul a).add (b.mul b)) (three.mul (two.mul (q.mul q))) :=
          three_cancel (h.trans ((congrArg two.mul ((congrArg (fun n : Nat => n.mul n) hq).trans
            (square_three q))).trans ((swap_two_three (three.mul (q.mul q))).trans
              (congrArg three.mul (swap_two_three (q.mul q))))))
        have parts := three_dvd_both a b (two.mul (q.mul q)) first
        parts.left.elim (fun c hc => parts.right.elim (fun d hd =>
          have second : Eq (three.mul ((c.mul c).add (d.mul d))) (two.mul (q.mul q)) :=
            three_cancel ((congrArg three.mul (Nat.mul_add three (c.mul c) (d.mul d))).trans
              ((Nat.mul_add three (three.mul (c.mul c)) (three.mul (d.mul d))).trans
                ((Eq.map₂ Nat.add
                  ((congrArg (fun n : Nat => n.mul n) hc).trans (square_three c))
                  ((congrArg (fun n : Nat => n.mul n) hd).trans (square_three d))).symm.trans
                    first)))
          have hqz : Not (Eq q Nat.zero) := fun z => hr (hq.trans ((congrArg three.mul z).trans
            (Nat.mul_zero three)))
          have hlt : Nat.lt q r := Eq.subst (motive := Nat.lt q) hq.symm (lt_triple hqz)
          smaller q hlt hqz c d second)))) r

/-- Two thirds of a nonzero square is never a sum of two squares. -/
theorem three_sum_squares_ne_two_square (r a b : Nat) (h : Not (Eq r Nat.zero)) :
    Not (Eq (Nat.zero.succ.succ.succ.mul ((a.mul a).add (b.mul b)))
      (Nat.zero.succ.succ.mul (r.mul r))) := descent r h a b

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem unitI_norm :
    Eq (Quaternion.mk Int.zero Int.one Int.zero Int.zero).normSq
      (Nat.zero.succ.mul Nat.zero.succ) := Omega.rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem tiltedI_norm :
    Eq (Quaternion.mk Int.zero Int.one Int.two Int.two).normSq
      (Nat.zero.succ.succ.succ.mul Nat.zero.succ.succ.succ) := Omega.rfl

/-- The unit quaternion `i`. -/
def unitI : PythSpinor :=
  ofNumerator ⟨Int.zero, Int.one, Int.zero, Int.zero⟩ Nat.zero unitI_norm

/-- The unit quaternion `(i + 2 j + 2 k) / 3`. -/
def tiltedI : PythSpinor :=
  ofNumerator ⟨Int.zero, Int.one, Int.two, Int.two⟩ Nat.zero.succ.succ tiltedI_norm

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The two point pairs have the same signed kernel, one half. -/
theorem kappa_spin_tilted :
    IntRatio.Equivalent (kappa_spin one unitI) (kappa_spin one tiltedI) := Omega.rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem axis_identities (p q : Quaternion) (m : Int) :
    let I := Quaternion.mk Int.zero Int.one Int.zero Int.zero
    let B := (p.mul I).mul q
    let C := (p.mul I).mul p.conj
    And (Eq ((p.dot p).mul B.x)
        ((p.mul I).mul (p.conj.mul ((p.mul Quaternion.one).mul q))).x)
      (And (Eq ((p.mul I).mul (p.conj.mul (scalar m))).x (m.mul C.x))
        (Eq (Int.two.mul ((Int.ofNat three).mul ((p.w.mul p.w).add (p.x.mul p.x))))
          (((Int.ofNat three).mul C.x).add ((Int.ofNat three).mul (p.dot p))))) :=
  let P := Polynomial.Coordinates.variables Nat.zero
  let Q := Polynomial.Coordinates.variables Nat.zero.succ.succ.succ.succ
  let M := Polynomial.Expr.var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ
  let I : Polynomial.Coordinates := ⟨.zero, .one, .zero, .zero⟩
  let J : Polynomial.Coordinates := ⟨.one, .zero, .zero, .zero⟩
  let T := Polynomial.Expr.one.double.add .one
  let v := Polynomial.Values.quaternion p (.quaternion q (.cons m .nil))
  let C := (P.mul I).mul P.conj
  And.intro (((P.dot P).mul ((P.mul I).mul Q).x).sound
      ((P.mul I).mul (P.conj.mul ((P.mul J).mul Q))).x v rfl)
    (And.intro (((P.mul I).mul (P.conj.mul ⟨M, .zero, .zero, .zero⟩)).x.sound (M.mul C.x) v rfl)
      ((Polynomial.Expr.one.double.mul (T.mul ((P.w.mul P.w).add (P.x.mul P.x)))).sound
        ((T.mul C.x).add (T.mul (P.dot P))) v rfl))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem four_times (n : Int) :
    Eq (n.add ((Int.ofNat three).mul n)) (Int.two.mul (Int.two.mul n)) :=
  let N := Polynomial.Expr.var Nat.zero
  let D := Polynomial.Expr.one.double
  (N.add ((D.add .one).mul N)).sound (D.mul (D.mul N)) (.cons n .nil) rfl

/-- No rational unit quaternions `p` and `q` satisfy `p q = 1` and `p i q = (i + 2j + 2k)/3`. -/
theorem no_unit_transport_tilted (p q : PythSpinor)
    (h : Equivalent ((p.mul one).mul q) one) :
    Not (Equivalent ((p.mul unitI).mul q) tiltedI) := fun g =>
  let P := p.num
  let I := Quaternion.mk Int.zero Int.one Int.zero Int.zero
  let m := Int.ofNat ((p.mul one).mul q).radius
  let B := (P.mul I).mul q.num
  let C := (P.mul I).mul P.conj
  let n := P.dot P
  let t := Int.ofNat three
  have hm : Not (Eq m Int.zero) := cast_radius_ne_zero ((p.mul one).mul q)
  have ids := axis_identities P q.num m
  have product : Eq ((P.mul Quaternion.one).mul q.num) (scalar m) :=
    (scale_one ((P.mul Quaternion.one).mul q.num)).symm.trans (h.trans (Quaternion.ext
      (a := scale m Quaternion.one) (b := scalar m) (Int.mul_one m) (Int.mul_zero m)
      (Int.mul_zero m) (Int.mul_zero m)))
  have image : Eq (t.mul B.x) m :=
    (congrArg Quaternion.x (Eq.trans (a := scale t B)
      (c := scale m ⟨Int.zero, Int.one, Int.two, Int.two⟩) g rfl)).trans (Int.mul_one m)
  have rotated : Eq (n.mul B.x) (m.mul C.x) :=
    ids.left.trans ((congrArg (fun u : Quaternion => ((P.mul I).mul (P.conj.mul u)).x)
      product).trans ids.right.left)
  have entry : Eq (t.mul C.x) n := Int.eq_of_mul_eq_mul_left hm
    ((Int.mul_left_comm m t C.x).trans ((congrArg t.mul rotated.symm).trans
      ((Int.mul_left_comm t n B.x).trans ((congrArg n.mul image).trans (Int.mul_comm n m)))))
  have total : Eq (t.mul ((P.w.mul P.w).add (P.x.mul P.x))) (Int.two.mul n) :=
    Int.eq_of_mul_eq_mul_left (Int.ofNat_succ_ne_zero Nat.zero.succ)
      (ids.right.right.trans ((congrArg (fun e : Int => e.add (t.mul n)) entry).trans
        (four_times n)))
  three_sum_squares_ne_two_square p.radius P.w.natAbs P.x.natAbs (Nat.succ_ne_zero p.radiusPred)
    (Int.ofNat_inj.mp ((congrArg t.mul
      (Eq.map₂ Int.add Int.natAbs_mul_self Int.natAbs_mul_self)).trans
        (total.trans (congrArg Int.two.mul (radius_dot p)))))

/-- Equal signed kernels do not imply a two-sided rational unit motion: the pairs `(1, i)` and
`(1, (i + 2j + 2k)/3)` have kernel one half, and no rational unit quaternions `p` and `q` carry
the first pair to the second by `x ↦ p x q`. -/
theorem not_rational_two_point_homogeneous :
    And (IntRatio.Equivalent (kappa_spin one unitI) (kappa_spin one tiltedI))
      (Not (Exists (fun p : PythSpinor => Exists (fun q : PythSpinor =>
        And (Equivalent ((p.mul one).mul q) one)
          (Equivalent ((p.mul unitI).mul q) tiltedI))))) :=
  And.intro kappa_spin_tilted (fun h => h.elim (fun p t => t.elim (fun q e =>
    no_unit_transport_tilted p q e.left e.right)))

end Omega.PythSpinor

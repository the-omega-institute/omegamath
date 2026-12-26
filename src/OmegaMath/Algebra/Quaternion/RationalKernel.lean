/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

import all OmegaInit.Prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Quaternion.Weighted
public import OmegaMath.Algebra.RatioFeatureKernel

/-!
Omega original.

The kernel `(1 + ⟨x, y⟩) / 2` on the group of rational weighted quaternions of norm one: it is
symmetric, invariant under translations on both sides, between zero and one, equal to one only on
the diagonal, positive semidefinite, and the group is not commutative.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- A rational kernel on a group whose elements are compared by a relation: it respects the
comparison, is symmetric, has values between zero and one, takes the value one exactly at related
points, is positive semidefinite over every ring as in `RatioCone`, and is invariant under common
left and right translations. -/
structure SeparatedBiInvariantKernel {X : Type} {rel : X → X → Prop} (G : GroupOps X rel)
    (K : X → X → FiniteRatio) : Prop where
  congr : ∀ {x x' y y' : X}, G.eqv x x' → G.eqv y y' → (K x y).Equivalent (K x' y')
  symm : ∀ x y : X, (K x y).Equivalent (K y x)
  nonneg : ∀ x y : X, FiniteRatio.Le FiniteRatio.zero (K x y)
  le_one : ∀ x y : X, FiniteRatio.Le (K x y) FiniteRatio.one
  separated : ∀ x y : X, Iff ((K x y).Equivalent FiniteRatio.one) (G.eqv x y)
  semidefinite : PositiveSemidefinite K
  left_invariant : ∀ g x y : X, (K (G.mul g x) (G.mul g y)).Equivalent (K x y)
  right_invariant : ∀ g x y : X, (K (G.mul x g) (G.mul y g)).Equivalent (K x y)

namespace RationalQuat

open FiniteRatio
open Polynomial (Expr Variables e0 e1 e2 e3 e4 e5 e6 e7)

/-- One half. -/
def half : FiniteRatio := ⟨Int.one, 1⟩

/-- Twice one half is one. -/
theorem half_add_half : (half.add half).Equivalent one := rfl

/-- One half is positive. -/
theorem half_pos : Lt zero half := And.intro (Int.NonNeg.mk 1) (fun h =>
  ne_zero_of_pos zero_lt_one (equivalent_trans (equivalent_symm half_add_half)
    (rationalRingLaws.add_congr (equivalent_symm h) (equivalent_symm h))))

/-- One half is nonnegative. -/
theorem half_nonneg : Le zero half := half_pos.left

/-- The rational quaternions of norm one with `i² = -a`, `j² = -b`. -/
abbrev Point (a b : FiniteRatio) : Type := UnitQuat rationalRing a b

/-- The group of rational quaternions of norm one with weights `a` and `b`. -/
def group (a b : FiniteRatio) : GroupOps (Point a b) UnitQuat.Same :=
  UnitQuat.group rationalRingLaws a b

/-- The inner product of two points. -/
def dot {a b : FiniteRatio} (x y : Point a b) : FiniteRatio :=
  WeightedQuat.inner rationalRing a b x.val y.val

/-- The kernel `(1 + ⟨x, y⟩) / 2`. -/
def kernel {a b : FiniteRatio} (x y : Point a b) : FiniteRatio := half.mul (one.add (dot x y))

private theorem law : rationalRing.Laws := rationalRingLaws

/-- An identity that holds up to a multiple of a difference `x - y` holds when `x` and `y` have
the same value. -/
theorem modulo {l s c x y : FiniteRatio} (e : x.Equivalent y)
    (h : l.Equivalent (s.add (c.mul (x.sub y)))) : l.Equivalent s :=
  equivalent_trans h (equivalent_trans
    (law.add_congr (law.refl s) (law.trans
      (law.mul_congr (law.refl c) (law.trans (law.sub_congr e (law.refl y)) (sub_self y)))
      (law.mul_zero c)))
    (law.add_zero s))

private theorem sum_nonneg {x y : FiniteRatio} (hx : Le zero x) (hy : Le zero y) :
    Le zero (x.add y) := ratioCone.nonneg_add hx hy

private theorem parts_zero {x y : FiniteRatio} (hx : Le zero x) (hy : Le zero y)
    (h : (x.add y).Equivalent zero) : And (x.Equivalent zero) (y.Equivalent zero) :=
  have left : ∀ {x y : FiniteRatio}, Le zero x → Le zero y → (x.add y).Equivalent zero →
      x.Equivalent zero := fun {x y} hx hy h =>
    le_antisymm (le_trans (le_congr (law.add_zero x) (law.refl (x.add y)) (add_le_add_left hy x))
      (le_of_equivalent h)) hx
  And.intro (left hx hy h) (left hy hx (law.trans (law.add_comm y x) h))

private theorem weighted_zero {a x : FiniteRatio} (ha : Lt zero a)
    (h : (a.mul (x.mul x)).Equivalent zero) : x.Equivalent zero :=
  (mul_eq_zero_iff.mp h).elim (fun e => (ne_zero_of_pos ha e).elim)
    (fun e => (mul_eq_zero_iff.mp e).elim (fun e => e) (fun e => e))

section Weights

variable {a b : FiniteRatio} (ha : Lt zero a) (hb : Lt zero b)
include ha hb

/-- With positive weights the norm is nonnegative. -/
theorem norm_nonneg (x : WeightedQuat FiniteRatio) :
    Le zero (WeightedQuat.norm rationalRing a b x) :=
  sum_nonneg (sum_nonneg (sum_nonneg (square_nonneg x.re)
    (mul_nonneg ha.left (square_nonneg x.im₁))) (mul_nonneg hb.left (square_nonneg x.im₂)))
    (mul_nonneg (mul_nonneg ha.left hb.left) (square_nonneg x.im₃))

/-- With positive weights only the zero quaternion has norm zero. -/
theorem zero_of_norm_zero {x : WeightedQuat FiniteRatio}
    (h : (WeightedQuat.norm rationalRing a b x).Equivalent zero) :
    And (x.re.Equivalent zero) (And (x.im₁.Equivalent zero)
      (And (x.im₂.Equivalent zero) (x.im₃.Equivalent zero))) :=
  have n0 := square_nonneg x.re
  have n1 := mul_nonneg ha.left (square_nonneg x.im₁)
  have n2 := mul_nonneg hb.left (square_nonneg x.im₂)
  have n3 := mul_nonneg (mul_nonneg ha.left hb.left) (square_nonneg x.im₃)
  have s3 := parts_zero (sum_nonneg (sum_nonneg n0 n1) n2) n3 h
  have s2 := parts_zero (sum_nonneg n0 n1) n2 s3.left
  have s1 := parts_zero n0 n1 s2.left
  And.intro ((mul_eq_zero_iff.mp s1.left).elim (fun e => e) (fun e => e))
    (And.intro (weighted_zero ha s1.right) (And.intro (weighted_zero hb s2.right)
      (weighted_zero (mul_pos ha hb) s3.right)))

end Weights

/-- For a sign `s`, a quarter of the norm of `x + s y` is `(1 + s ⟨x, y⟩) / 2`. -/
theorem quarter_norm {a b : FiniteRatio} (s : FiniteRatio) (hs : (s.mul s).Equivalent one)
    (x y : Point a b) :
    ((half.mul half).mul (WeightedQuat.norm rationalRing a b
        (WeightedQuat.add rationalRing x.val (WeightedQuat.scale rationalRing s y.val)))).Equivalent
      (half.mul (one.add (s.mul (dot x y)))) :=
  let t := s.mul (dot x y)
  have expanded : (WeightedQuat.norm rationalRing a b (WeightedQuat.add rationalRing x.val
      (WeightedQuat.scale rationalRing s y.val))).Equivalent
      ((one.add ((one.add one).mul t)).add (one.mul one)) :=
    law.trans (WeightedQuat.norm_add_scale law s x.val y.val)
      (law.add_congr (law.add_congr x.unit (law.refl _)) (law.mul_congr hs y.unit))
  law.trans (law.mul_congr (law.refl _) expanded)
    (modulo (c := half.mul (one.add t)) half_add_half
      (Polynomial.prove rationalRing law (.cons half (.cons t (.nil rationalRing)))
        (.mul (.mul e0 e0) (.add (.add .one (.mul Expr.two e1)) (.mul .one .one)))
        (.add (.mul e0 (.add .one e1))
          (.mul (.mul e0 (.add .one e1)) (.sub (.add e0 e0) .one))) rfl))

/-- A quarter of the norm of a sum is the kernel. -/
theorem kernel_eq_norm_add {a b : FiniteRatio} (x y : Point a b) :
    ((half.mul half).mul (WeightedQuat.norm rationalRing a b
        (WeightedQuat.add rationalRing x.val
          (WeightedQuat.scale rationalRing one y.val)))).Equivalent
      (kernel x y) :=
  law.trans (quarter_norm one (law.mul_one one) x y)
    (law.mul_congr (law.refl half) (law.add_congr (law.refl one) (law.one_mul (dot x y))))

/-- A quarter of the norm of a difference is one minus the kernel. -/
theorem one_sub_kernel_eq_norm_sub {a b : FiniteRatio} (x y : Point a b) :
    ((half.mul half).mul (WeightedQuat.norm rationalRing a b (WeightedQuat.add rationalRing x.val
        (WeightedQuat.scale rationalRing one.neg y.val)))).Equivalent
      (one.sub (kernel x y)) :=
  law.trans (quarter_norm one.neg rfl x y)
    (modulo (c := one) half_add_half
      (Polynomial.prove rationalRing law (.cons half (.cons (dot x y) (.nil rationalRing)))
        (.mul e0 (.add .one (.mul (.neg .one) e1)))
        (.add (.sub .one (.mul e0 (.add .one e1))) (.mul .one (.sub (.add e0 e0) .one))) rfl))

/-- The five features of a point: the constant one and its four coordinates. -/
def feature {a b : FiniteRatio} (k : Nat) (x : Point a b) : FiniteRatio :=
  Nat.rec (motive := fun _ => FiniteRatio) one (fun k _ =>
    Nat.rec (motive := fun _ => FiniteRatio) x.val.re (fun k _ =>
      Nat.rec (motive := fun _ => FiniteRatio) x.val.im₁ (fun k _ =>
        Nat.rec (motive := fun _ => FiniteRatio) x.val.im₂ (fun _ _ => x.val.im₃) k) k) k) k

/-- The weights `1/2`, `1/2`, `a/2`, `b/2`, `ab/2` of the five features. -/
def featureWeight (a b : FiniteRatio) (k : Nat) : FiniteRatio :=
  half.mul (Nat.rec (motive := fun _ => FiniteRatio) one (fun k _ =>
    Nat.rec (motive := fun _ => FiniteRatio) one (fun k _ =>
      Nat.rec (motive := fun _ => FiniteRatio) a (fun k _ =>
        Nat.rec (motive := fun _ => FiniteRatio) b (fun _ _ => a.mul b) k) k) k) k)

/-- With positive weights `a` and `b` the five feature weights are nonnegative. -/
theorem featureWeight_nonneg {a b : FiniteRatio} (ha : Lt zero a) (hb : Lt zero b) :
    ∀ k, Le zero (featureWeight a b k) :=
  fun k => mul_nonneg half_nonneg
    (Nat.rec (motive := fun k => Le zero (Nat.rec (motive := fun _ => FiniteRatio) one
        (fun k _ => Nat.rec (motive := fun _ => FiniteRatio) one (fun k _ =>
          Nat.rec (motive := fun _ => FiniteRatio) a (fun k _ =>
            Nat.rec (motive := fun _ => FiniteRatio) b (fun _ _ => a.mul b) k) k) k) k))
      zero_le_one (fun k _ => Nat.rec (motive := fun k => Le zero
          (Nat.rec (motive := fun _ => FiniteRatio) one (fun k _ =>
            Nat.rec (motive := fun _ => FiniteRatio) a (fun k _ =>
              Nat.rec (motive := fun _ => FiniteRatio) b (fun _ _ => a.mul b) k) k) k))
        zero_le_one (fun k _ => Nat.rec (motive := fun k => Le zero
            (Nat.rec (motive := fun _ => FiniteRatio) a (fun k _ =>
              Nat.rec (motive := fun _ => FiniteRatio) b (fun _ _ => a.mul b) k) k))
          ha.left (fun k _ => Nat.rec (motive := fun k => Le zero
              (Nat.rec (motive := fun _ => FiniteRatio) b (fun _ _ => a.mul b) k))
            hb.left (fun _ _ => mul_nonneg ha.left hb.left) k) k) k) k)

/-- The kernel is the weighted sum of the products of the five features:
`K(p, q) = (1 + p₀q₀ + a p₁q₁ + b p₂q₂ + ab p₃q₃) / 2`. -/
theorem kernel_features {a b : FiniteRatio} (x y : Point a b) :
    (kernel x y).Equivalent (sumRange zero FiniteRatio.add
      (fun k => (featureWeight a b k).mul ((feature k x).mul (feature k y))) 5) :=
  let u := x.val.re.mul y.val.re
  let v := x.val.im₁.mul y.val.im₁
  let w := x.val.im₂.mul y.val.im₂
  let z := x.val.im₃.mul y.val.im₃
  Polynomial.prove rationalRing law
    (.cons half (.cons a (.cons b (.cons u (.cons v (.cons w (.cons z (.nil rationalRing))))))))
    (.mul e0 (.add .one (.add (.add (.add e3 (.mul e1 e4)) (.mul e2 e5))
      (.mul (.mul e1 e2) e6))))
    (.add (.add (.add (.add (.add .zero (.mul (.mul e0 .one) (.mul .one .one)))
      (.mul (.mul e0 .one) e3)) (.mul (.mul e0 e1) e4)) (.mul (.mul e0 e2) e5))
      (.mul (.mul e0 (.mul e1 e2)) e6)) rfl

/-- With positive weights the kernel `(1 + ⟨x, y⟩) / 2` on the norm-one group is symmetric,
bi-invariant, positive semidefinite, between zero and one, and one exactly on the diagonal. -/
theorem kernel_separated {a b : FiniteRatio} (ha : Lt zero a) (hb : Lt zero b) :
    SeparatedBiInvariantKernel (group a b) kernel where
  congr := fun h g => law.mul_congr (law.refl half) (law.add_congr (law.refl one)
    (WeightedQuat.inner_congr law h g))
  symm := fun x y => law.mul_congr (law.refl half) (law.add_congr (law.refl one)
    (WeightedQuat.inner_comm law x.val y.val))
  nonneg := fun x y => le_congr (equivalent_refl zero) (kernel_eq_norm_add x y)
    (mul_nonneg (mul_nonneg half_nonneg half_nonneg) (norm_nonneg ha hb _))
  le_one := fun x y => sub_nonneg_iff.mp (le_congr (equivalent_refl zero)
    (one_sub_kernel_eq_norm_sub x y)
    (mul_nonneg (mul_nonneg half_nonneg half_nonneg) (norm_nonneg ha hb _)))
  separated := fun x y => Iff.intro
    (fun h =>
      have vanish : ((half.mul half).mul (WeightedQuat.norm rationalRing a b
          (WeightedQuat.add rationalRing x.val
            (WeightedQuat.scale rationalRing one.neg y.val)))).Equivalent zero :=
        law.trans (one_sub_kernel_eq_norm_sub x y)
          (law.trans (law.sub_congr (law.refl one) h) (sub_self one))
      have parts := zero_of_norm_zero ha hb ((mul_eq_zero_iff.mp vanish).elim
        (fun e => (ne_zero_of_pos (mul_pos half_pos half_pos) e).elim) (fun e => e))
      have back : ∀ {u v : FiniteRatio}, (u.add (one.neg.mul v)).Equivalent zero →
          u.Equivalent v := fun {u v} e =>
        modulo (c := one) e (Polynomial.prove rationalRing law
          (.cons u (.cons v (.nil rationalRing))) e0
          (.add e1 (.mul .one (.sub (.add e0 (.mul (.neg .one) e1)) .zero))) rfl)
      And.intro (back parts.left) (And.intro (back parts.right.left)
        (And.intro (back parts.right.right.left) (back parts.right.right.right))))
    (fun h => law.trans (law.mul_congr (law.refl half) (law.add_congr (law.refl one)
        (law.trans (WeightedQuat.inner_congr law h (WeightedQuat.same_refl law y.val)) y.unit)))
      rfl)
  semidefinite := positiveSemidefinite_of_features 5 (featureWeight a b) feature
    (featureWeight_nonneg ha hb) kernel_features
  left_invariant := fun g x y => law.mul_congr (law.refl half) (law.add_congr (law.refl one)
    (law.trans (WeightedQuat.inner_mul_left law g.val x.val y.val)
      (law.trans (law.mul_congr g.unit (law.refl (dot x y))) (law.one_mul (dot x y)))))
  right_invariant := fun g x y => law.mul_congr (law.refl half) (law.add_congr (law.refl one)
    (law.trans (WeightedQuat.inner_mul_right law g.val x.val y.val)
      (law.trans (law.mul_congr g.unit (law.refl (dot x y))) (law.one_mul (dot x y)))))

/-- The kernel vanishes between the unit element and its negative. -/
theorem kernel_neg_one (a b : FiniteRatio) :
    (kernel (group a b).one (UnitQuat.neg rationalRingLaws (group a b).one)).Equivalent zero :=
  let z := Expr.zero
  let o := Expr.one
  let n := Expr.neg
  Polynomial.prove rationalRing law (.cons half (.cons a (.cons b (.nil rationalRing))))
    (.mul e0 (.add o (.add (.add (.add (.mul o (n o)) (.mul e1 (.mul z (n z))))
      (.mul e2 (.mul z (n z)))) (.mul (.mul e1 e2) (.mul z (n z)))))) z rfl

/-! ### Two elements that do not commute -/

/-- The factor `1 / (1 + a)` inverts `1 + a` for positive `a`. -/
theorem cayley_unit {a : FiniteRatio} (ha : Lt zero a) :
    ((one.add a).mul (one.add a).inv).Equivalent one :=
  mul_inv_cancel_of_ne (ne_zero_of_pos
    (lt_of_lt_of_le zero_lt_one (le_congr (law.add_zero one) (law.refl _)
      (add_le_add_left ha.left one))))

/-- The point `((1 - a) / (1 + a), 2 / (1 + a), 0, 0)`. -/
def turnFirst {a : FiniteRatio} (b : FiniteRatio) (ha : Lt zero a) : Point a b where
  val := ⟨(one.sub a).mul (one.add a).inv, (one.add one).mul (one.add a).inv, zero, zero⟩
  unit :=
    let law := rationalRingLaws
    let g := (one.add a).inv
    let p := Expr.add .one e0
    modulo (c := ((one.add a).mul g).add one) (cayley_unit ha)
      (Polynomial.prove rationalRing law (.cons a (.cons b (.cons g (.nil rationalRing))))
        (.add (.add (.add (.mul (.mul (.sub .one e0) e2) (.mul (.sub .one e0) e2))
            (.mul e0 (.mul (.mul Expr.two e2) (.mul Expr.two e2))))
          (.mul e1 (.mul .zero .zero))) (.mul (.mul e0 e1) (.mul .zero .zero)))
        (.add .one (.mul (.add (.mul p e2) .one) (.sub (.mul p e2) .one))) rfl)

/-- The point `((1 - b) / (1 + b), 0, 2 / (1 + b), 0)`. -/
def turnSecond (a : FiniteRatio) {b : FiniteRatio} (hb : Lt zero b) : Point a b where
  val := ⟨(one.sub b).mul (one.add b).inv, zero, (one.add one).mul (one.add b).inv, zero⟩
  unit :=
    let law := rationalRingLaws
    let g := (one.add b).inv
    let p := Expr.add .one e1
    modulo (c := ((one.add b).mul g).add one) (cayley_unit hb)
      (Polynomial.prove rationalRing law (.cons a (.cons b (.cons g (.nil rationalRing))))
        (.add (.add (.add (.mul (.mul (.sub .one e1) e2) (.mul (.sub .one e1) e2))
            (.mul e0 (.mul .zero .zero)))
          (.mul e1 (.mul (.mul Expr.two e2) (.mul Expr.two e2))))
          (.mul (.mul e0 e1) (.mul .zero .zero)))
        (.add .one (.mul (.add (.mul p e2) .one) (.sub (.mul p e2) .one))) rfl)

/-- With positive weights the norm-one group is not commutative. -/
theorem turns_not_commuting {a b : FiniteRatio} (ha : Lt zero a) (hb : Lt zero b) :
    Not ((group a b).eqv ((group a b).mul (turnFirst b ha) (turnSecond a hb))
      ((group a b).mul (turnSecond a hb) (turnFirst b ha))) := fun h =>
  let g := (one.add a).inv
  let k := (one.add b).inv
  let u := (one.add one).mul g
  let v := (one.add one).mul k
  let p := (one.sub a).mul g
  let q := (one.sub b).mul k
  have invPos : ∀ {a : FiniteRatio}, Lt zero a → Lt zero (one.add a).inv := fun ha =>
    inv_pos_iff.mpr (lt_of_lt_of_le zero_lt_one (le_congr (law.add_zero one) (law.refl _)
      (add_le_add_left ha.left one)))
  have twoPos : Lt zero (one.add one) := lt_of_lt_of_le zero_lt_one
    (le_congr (law.add_zero one) (law.refl _) (add_le_add_left zero_le_one one))
  have positive : Lt zero (u.mul v) :=
    mul_pos (mul_pos twoPos (invPos ha)) (mul_pos twoPos (invPos hb))
  let z := Expr.zero
  have doubled : ((u.mul v).add (u.mul v)).Equivalent zero :=
    modulo (c := one) h.right.right.right
      (Polynomial.prove rationalRing law
        (.cons u (.cons v (.cons p (.cons q (.nil rationalRing)))))
        (.add (.mul e0 e1) (.mul e0 e1))
        (.add z (.mul .one (.sub
          (.add (.add (.mul e2 z) (.mul z e3)) (.sub (.mul e0 e1) (.mul z z)))
          (.add (.add (.mul e3 z) (.mul z e2)) (.sub (.mul z z) (.mul e1 e0)))))) rfl)
  ne_zero_of_pos positive (parts_zero positive.left positive.left doubled).left

end RationalQuat
end Omega

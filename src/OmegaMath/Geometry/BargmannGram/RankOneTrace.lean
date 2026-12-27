/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Matrix.RangeMatrix
public import OmegaMath.Matrix.GramDeterminant
public import OmegaMath.Data.FiniteRatio.Order
import OmegaMath.Matrix.LagrangeSchur.CauchyEquality
public import OmegaMath.Geometry.BargmannGram.Coordinates
import OmegaMath.Geometry.BargmannGram.Fractions
import OmegaMath.Geometry.BargmannGram.Identities

/-!
Omega original.

The cyclic three-point invariant of rational vectors in every finite dimension: it is the trace of
a product of three rank-one projections, its square is the product of the squared overlaps, it
depends only on the three lines, and it closes the normalized Gram determinant.
-/

noncomputable section

@[expose] public section

namespace Omega.Geometry.BargmannGram.RankOne

open Omega.Polynomial
open Omega.FiniteRatio
open Omega.RangeMatrix (outer product trace)

private theorem law : rationalRing.Laws := rationalRingLaws

/-- The pairing of the first `n` coordinates of two rational vectors. -/
def dot (n : Nat) (u v : Nat → FiniteRatio) : FiniteRatio := RangeMatrix.dot rationalRing n u v

/-- The squared length of the first `n` coordinates. -/
def normSq (n : Nat) (v : Nat → FiniteRatio) : FiniteRatio := dot n v v

/-- The projection `v vᵀ / ⟨v,v⟩` onto the line of `v`; it is the zero matrix when `v` is zero. -/
def projection (n : Nat) (v : Nat → FiniteRatio) : Nat → Nat → FiniteRatio :=
  outer rationalRing (normSq n v).inv v v

/-- The squared overlap `⟨a,b⟩² / (⟨a,a⟩⟨b,b⟩)`. -/
def overlap (n : Nat) (a b : Nat → FiniteRatio) : FiniteRatio :=
  (dot n a b).square.mul ((normSq n a).mul (normSq n b)).inv

/-- The cyclic invariant `⟨a,b⟩⟨b,c⟩⟨c,a⟩ / (⟨a,a⟩⟨b,b⟩⟨c,c⟩)`. -/
def loop (n : Nat) (a b c : Nat → FiniteRatio) : FiniteRatio :=
  (((dot n a b).mul (dot n b c)).mul (dot n c a)).mul
    (((normSq n a).mul (normSq n b)).mul (normSq n c)).inv

/-- The determinant of the three by three matrix of pairings over the product of the three squared
lengths. -/
def gram (n : Nat) (a b c : Nat → FiniteRatio) : FiniteRatio :=
  (GramDeterminant.det3 rationalRing (dot n a a) (dot n a b) (dot n a c) (dot n b a) (dot n b b)
    (dot n b c) (dot n c a) (dot n c b) (dot n c c)).mul
    (((normSq n a).mul (normSq n b)).mul (normSq n c)).inv

private theorem inv_triple (x y z : FiniteRatio) :
    ((x.mul y).mul z).inv.Equivalent ((x.inv.mul y.inv).mul z.inv) :=
  law.trans (inv_mul (x.mul y) z) (law.mul_congr (inv_mul x y) (law.refl z.inv))

private theorem dot_comm (n : Nat) (u v : Nat → FiniteRatio) :
    (dot n u v).Equivalent (dot n v u) := RangeMatrix.dot_comm rationalRing law n u v

/-- The matrix `v vᵀ / ⟨v,v⟩` is idempotent in every dimension. -/
theorem projection_idempotent (n : Nat) (v : Nat → FiniteRatio) (i j : Nat) :
    (product rationalRing n (projection n v) (projection n v) i j).Equivalent
      (projection n v i j) :=
  let N := normSq n v
  have scalar : ((N.inv.mul N.inv).mul N).Equivalent N.inv :=
    (equivalent_or_not N zero).elim
      (fun e => law.trans (mul_eq_zero_iff.mpr (Or.inr e)) (law.symm (inv_zero e)))
      (fun e => law.trans (law.mul_assoc N.inv N.inv N) (law.trans
        (law.mul_congr (law.refl N.inv) (law.trans (law.mul_comm N.inv N)
          (mul_inv_cancel_of_ne e))) (law.mul_one N.inv)))
  law.trans (RangeMatrix.product_outer rationalRing law n N.inv N.inv v v v v i j)
    (law.mul_congr scalar (law.refl ((v i).mul (v j))))

/-- The projection onto the line of a vector of nonzero length has trace one. -/
theorem trace_projection (n : Nat) (v : Nat → FiniteRatio)
    (h : Not ((normSq n v).Equivalent zero)) :
    (trace rationalRing n (projection n v)).Equivalent one :=
  law.trans (RangeMatrix.trace_outer rationalRing law n (normSq n v).inv v v)
    (law.trans (law.mul_comm (normSq n v).inv (normSq n v)) (mul_inv_cancel_of_ne h))

/-- In every dimension the trace of the product of the three projections onto the lines of `a`,
`b` and `c` is their cyclic invariant. -/
theorem trace_projection_triple (n : Nat) (a b c : Nat → FiniteRatio) :
    (trace rationalRing n (product rationalRing n
      (product rationalRing n (projection n a) (projection n b)) (projection n c))).Equivalent
      (loop n a b c) :=
  let x := normSq n a
  let y := normSq n b
  let z := normSq n c
  let p := ((dot n a b).mul (dot n b c)).mul (dot n c a)
  law.trans (RangeMatrix.trace_outer_triple rationalRing law n x.inv y.inv z.inv a b c)
    (law.trans (law.mul_comm ((x.inv.mul y.inv).mul z.inv) p)
      (law.mul_congr (law.refl p) (law.symm (inv_triple x y z))))

/-- In every dimension the square of the cyclic invariant is the product of the three squared
overlaps. -/
theorem loop_sq (n : Nat) (a b c : Nat → FiniteRatio) :
    (loop n a b c).square.Equivalent
      (((overlap n a b).mul (overlap n b c)).mul (overlap n c a)) :=
  let x := normSq n a
  let y := normSq n b
  let z := normSq n c
  let p := dot n a b
  let q := dot n b c
  let s := dot n c a
  have left := law.mul_congr (law.refl ((p.mul q).mul s)) (inv_triple x y z)
  have side := fun (t u v : FiniteRatio) =>
    law.mul_congr (law.refl t.square) (law.symm (inv_mul u v))
  law.trans (law.mul_congr left left)
    (law.trans (prove rationalRing law (.cons p (.cons q (.cons s (.cons x.inv (.cons y.inv
        (.cons z.inv (Variables.nil rationalRing)))))))
      (((e0.mul e1).mul e2).mul ((e3.mul e4).mul e5)).square
      (((e0.square.mul (e3.mul e4)).mul (e1.square.mul (e4.mul e5))).mul
        (e2.square.mul (e5.mul e3))) rfl)
      (law.mul_congr (law.mul_congr (side p x y) (side q y z)) (side s z x)))

/-- The entries of the vector `k v`. -/
def scale (k : FiniteRatio) (v : Nat → FiniteRatio) : Nat → FiniteRatio := fun i => k.mul (v i)

private theorem square_inv_cancel {k : FiniteRatio} (h : Not (k.Equivalent zero)) :
    (k.square.mul k.square.inv).Equivalent one :=
  mul_inv_cancel_of_ne (fun e => (mul_eq_zero_iff.mp e).elim h h)

private theorem inv_scaled (k x : FiniteRatio) :
    (k.square.mul x).inv.Equivalent (k.square.inv.mul x.inv) := inv_mul k.square x

/-- Rational factors other than zero, of either sign, do not change the cyclic invariant. -/
theorem loop_scale (n : Nat) (a b c : Nat → FiniteRatio) (k l m : FiniteRatio)
    (hk : Not (k.Equivalent zero)) (hl : Not (l.Equivalent zero))
    (hm : Not (m.Equivalent zero)) :
    (loop n (scale k a) (scale l b) (scale m c)).Equivalent (loop n a b c) :=
  let x := normSq n a
  let y := normSq n b
  let z := normSq n c
  let t := ((dot n a b).mul (dot n b c)).mul (dot n c a)
  let pairing := fun s t u v => RangeMatrix.dot_scale rationalRing law n s t u v
  let K := k.square
  let L := l.square
  let M := m.square
  have pairings := law.trans
    (law.mul_congr (law.mul_congr (pairing k l a b) (pairing l m b c)) (pairing m k c a))
    (prove rationalRing law (.cons k (.cons l (.cons m (.cons (dot n a b) (.cons (dot n b c)
        (.cons (dot n c a) (Variables.nil rationalRing)))))))
      ((((e0.mul e1).mul e3).mul ((e1.mul e2).mul e4)).mul ((e2.mul e0).mul e5))
      (((e0.square.mul e1.square).mul e2.square).mul ((e3.mul e4).mul e5)) rfl)
  have lengths := law.trans (inv_congr (law.mul_congr (law.mul_congr (pairing k k a a)
      (pairing l l b b)) (pairing m m c c)))
    (law.trans (inv_triple (K.mul x) (L.mul y) (M.mul z))
      (law.mul_congr (law.mul_congr (inv_scaled k x) (inv_scaled l y)) (inv_scaled m z)))
  have units := law.mul_congr (law.mul_congr (square_inv_cancel hk) (square_inv_cancel hl))
    (square_inv_cancel hm)
  let w := (x.inv.mul y.inv).mul z.inv
  law.trans (law.mul_congr pairings lengths)
    (law.trans (law.mul_congr (law.refl _) (prove rationalRing law
        (.cons K.inv (.cons x.inv (.cons L.inv (.cons y.inv (.cons M.inv (.cons z.inv
          (Variables.nil rationalRing)))))))
        (((e0.mul e1).mul (e2.mul e3)).mul (e4.mul e5))
        (((e0.mul e2).mul e4).mul ((e1.mul e3).mul e5)) rfl))
      (law.trans (prove rationalRing law
          (.cons K (.cons L (.cons M (.cons t (.cons K.inv (.cons L.inv (.cons M.inv (.cons w
            (Variables.nil rationalRing)))))))))
          ((((e0.mul e1).mul e2).mul e3).mul (((e4.mul e5).mul e6).mul e7))
          ((((e0.mul e4).mul (e1.mul e5)).mul (e2.mul e6)).mul (e3.mul e7)) rfl)
        (law.trans (law.mul_congr units (law.refl (t.mul w)))
          (law.trans (prove rationalRing law (.cons (t.mul w) (Variables.nil rationalRing))
              (((Expr.one.mul .one).mul .one).mul e0) e0 rfl)
            (law.mul_congr (law.refl t) (law.symm (inv_triple x y z)))))))

/-- Rational factors other than zero, of either sign, do not change the squared overlap. -/
theorem overlap_scale (n : Nat) (a b : Nat → FiniteRatio) (k l : FiniteRatio)
    (hk : Not (k.Equivalent zero)) (hl : Not (l.Equivalent zero)) :
    (overlap n (scale k a) (scale l b)).Equivalent (overlap n a b) :=
  let x := normSq n a
  let y := normSq n b
  let p := dot n a b
  let K := k.square
  let L := l.square
  let pairing := fun s t u v => RangeMatrix.dot_scale rationalRing law n s t u v
  have lengths := law.trans (inv_congr (law.mul_congr (pairing k k a a) (pairing l l b b)))
    (law.trans (inv_mul (K.mul x) (L.mul y)) (law.mul_congr (inv_scaled k x) (inv_scaled l y)))
  law.trans (law.mul_congr (law.mul_congr (pairing k l a b) (pairing k l a b)) lengths)
    (law.trans (prove rationalRing law (.cons k (.cons l (.cons p (.cons K.inv (.cons L.inv
        (.cons x.inv (.cons y.inv (Variables.nil rationalRing))))))))
        (((e0.mul e1).mul e2).square.mul ((e3.mul e5).mul (e4.mul e6)))
        (((e0.square.mul e3).mul (e1.square.mul e4)).mul (e2.square.mul (e5.mul e6))) rfl)
      (law.trans (law.mul_congr (law.trans (law.mul_congr (square_inv_cancel hk)
          (square_inv_cancel hl)) (law.mul_one one)) (law.refl _))
        (law.trans (law.one_mul _)
          (law.mul_congr (law.refl p.square) (law.symm (inv_mul x y))))))

/-- The normalized Gram determinant is `⟨a,a⟩⟨b,b⟩⟨c,c⟩ + 2⟨a,b⟩⟨b,c⟩⟨c,a⟩ - ⟨a,b⟩²⟨c,c⟩ -
⟨b,c⟩²⟨a,a⟩ - ⟨c,a⟩²⟨b,b⟩` over the product of the three squared lengths. -/
theorem gram_symmetric (n : Nat) (a b c : Nat → FiniteRatio) :
    (gram n a b c).Equivalent
      ((GramDeterminant.symmetricValue rationalRing (normSq n a) (normSq n b) (normSq n c)
        (dot n a b) (dot n b c) (dot n c a)).mul
        (((normSq n a).mul (normSq n b)).mul (normSq n c)).inv) :=
  let x := normSq n a
  let y := normSq n b
  let z := normSq n c
  let p := dot n a b
  let q := dot n b c
  let s := dot n c a
  let D := GramDeterminant.det3 rationalRing
  have cell := fun {e f g h : FiniteRatio} (m : e.Equivalent f) (k : g.Equivalent h) =>
    law.mul_congr m k
  have hac := dot_comm n a c
  have hba := dot_comm n b a
  have hcb := dot_comm n c b
  have symmetric : (D x p (dot n a c) (dot n b a) y q s (dot n c b) z).Equivalent
      (D x p s p y q s q z) :=
    law.add_congr
      (law.sub_congr (cell (law.refl x) (law.sub_congr (law.refl (y.mul z))
          (cell (law.refl q) hcb)))
        (cell (law.refl p) (law.sub_congr (cell hba (law.refl z)) (law.refl (q.mul s)))))
      (cell hac (law.sub_congr (cell hba hcb) (law.refl (y.mul s))))
  have value := law.trans symmetric (GramDeterminant.det3_symmetric rationalRing law x y z p q s)
  law.mul_congr value (law.refl _)

/-- In every dimension the normalized Gram determinant of three vectors of nonzero length is
`1 + 2B - (κ(a,b) + κ(b,c) + κ(c,a))`. -/
theorem gram_closed (n : Nat) (a b c : Nat → FiniteRatio)
    (ha : Not ((normSq n a).Equivalent zero)) (hb : Not ((normSq n b).Equivalent zero))
    (hc : Not ((normSq n c).Equivalent zero)) :
    (gram n a b c).Equivalent
      ((one.add (rationalRing.two.mul (loop n a b c))).sub
        (((overlap n a b).add (overlap n b c)).add (overlap n c a))) :=
  let x := normSq n a
  let y := normSq n b
  let z := normSq n c
  let p := dot n a b
  let q := dot n b c
  let s := dot n c a
  have ux := mul_inv_cancel_of_ne ha
  have uy := mul_inv_cancel_of_ne hb
  have uz := mul_inv_cancel_of_ne hc
  have value := gram_symmetric n a b c
  let X := x.mul x.inv
  let Y := y.mul y.inv
  let Z := z.mul z.inv
  let i := x.inv
  let j := y.inv
  let k := z.inv
  let B := ((p.mul q).mul s).mul ((i.mul j).mul k)
  let two := rationalRing.two
  let distributed := (((X.mul Y).mul Z).add (two.mul B)).sub
    ((((p.square.mul (i.mul j)).mul Z).add ((q.square.mul (j.mul k)).mul X)).add
      ((s.square.mul (k.mul i)).mul Y))
  have split : ((GramDeterminant.symmetricValue rationalRing x y z p q s).mul
      ((i.mul j).mul k)).Equivalent distributed :=
    let W := (i.mul j).mul k
    let main := (x.mul y).mul z
    let cross := (p.mul q).mul s
    let u₁ := p.square.mul z
    let u₂ := q.square.mul x
    let u₃ := s.square.mul y
    law.trans (prove rationalRing law (.cons main (.cons cross (.cons u₁ (.cons u₂ (.cons u₃
          (.cons W (Variables.nil rationalRing)))))))
        (((e0.add (Expr.two.mul e1)).sub ((e2.add e3).add e4)).mul e5)
        (((e0.mul e5).add (Expr.two.mul (e1.mul e5))).sub
          (((e2.mul e5).add (e3.mul e5)).add (e4.mul e5))) rfl)
      (law.sub_congr
        (law.add_congr (prove rationalRing law (.cons x (.cons y (.cons z (.cons i (.cons j
            (.cons k (Variables.nil rationalRing)))))))
          (((e0.mul e1).mul e2).mul ((e3.mul e4).mul e5))
          (((e0.mul e3).mul (e1.mul e4)).mul (e2.mul e5)) rfl) (law.refl (two.mul B)))
        (law.add_congr (law.add_congr
          (prove rationalRing law (.cons p (.cons z (.cons i (.cons j (.cons k
            (Variables.nil rationalRing))))))
            ((e0.square.mul e1).mul ((e2.mul e3).mul e4))
            ((e0.square.mul (e2.mul e3)).mul (e1.mul e4)) rfl)
          (prove rationalRing law (.cons q (.cons x (.cons i (.cons j (.cons k
            (Variables.nil rationalRing))))))
            ((e0.square.mul e1).mul ((e2.mul e3).mul e4))
            ((e0.square.mul (e3.mul e4)).mul (e1.mul e2)) rfl))
          (prove rationalRing law (.cons s (.cons y (.cons i (.cons j (.cons k
            (Variables.nil rationalRing))))))
            ((e0.square.mul e1).mul ((e2.mul e3).mul e4))
            ((e0.square.mul (e4.mul e2)).mul (e1.mul e3)) rfl)))
  have drop := fun (t : FiniteRatio) {u : FiniteRatio} (h : u.Equivalent one) =>
    law.trans (law.mul_congr (law.refl t) h) (law.mul_one t)
  have join := fun (t u v : FiniteRatio) => law.mul_congr (law.refl t.square)
    (law.symm (inv_mul u v))
  law.trans (law.trans value (law.mul_congr (law.refl _) (inv_triple x y z)))
    (law.trans split
      (law.sub_congr
        (law.add_congr (law.trans (drop (X.mul Y) uz) (law.trans (drop X uy) ux))
          (law.mul_congr (law.refl two)
            (law.mul_congr (law.refl ((p.mul q).mul s)) (law.symm (inv_triple x y z)))))
        (law.add_congr (law.add_congr (law.trans (drop _ uz) (join p x y))
          (law.trans (drop _ ux) (join q y z))) (law.trans (drop _ uy) (join s z x)))))

/-- Rational factors other than zero, of either sign, do not change the normalized Gram
determinant. -/
theorem gram_scale (n : Nat) (a b c : Nat → FiniteRatio) (k l m : FiniteRatio)
    (hk : Not (k.Equivalent zero)) (hl : Not (l.Equivalent zero))
    (hm : Not (m.Equivalent zero)) :
    (gram n (scale k a) (scale l b) (scale m c)).Equivalent (gram n a b c) :=
  let N := fun a b c : Nat → FiniteRatio => ((normSq n a).mul (normSq n b)).mul (normSq n c)
  have length := fun (k : FiniteRatio) (v : Nat → FiniteRatio) =>
    RangeMatrix.dot_scale rationalRing law n k k v v
  have degenerate := fun (u v w : Nat → FiniteRatio) (e : (N u v w).Equivalent zero) =>
    (mul_eq_zero_iff.mpr (Or.inr (inv_zero e)) : (gram n u v w).Equivalent zero)
  have lengths : (N (scale k a) (scale l b) (scale m c)).Equivalent
      (((k.square.mul l.square).mul m.square).mul (N a b c)) :=
    law.trans (law.mul_congr (law.mul_congr (length k a) (length l b)) (length m c))
      (prove rationalRing law (.cons k.square (.cons l.square (.cons m.square (.cons (normSq n a)
          (.cons (normSq n b) (.cons (normSq n c) (Variables.nil rationalRing)))))))
        (((e0.mul e3).mul (e1.mul e4)).mul (e2.mul e5))
        (((e0.mul e1).mul e2).mul ((e3.mul e4).mul e5)) rfl)
  (equivalent_or_not (N a b c) zero).elim
    (fun e => law.trans
      (degenerate _ _ _ (law.trans lengths (mul_eq_zero_iff.mpr (Or.inr e))))
      (law.symm (degenerate a b c e)))
    (fun h =>
      have ha := fun e => h (mul_eq_zero_iff.mpr (Or.inl (mul_eq_zero_iff.mpr (Or.inl e))))
      have hb := fun e => h (mul_eq_zero_iff.mpr (Or.inl (mul_eq_zero_iff.mpr (Or.inr e))))
      have hc := fun e => h (mul_eq_zero_iff.mpr (Or.inr e))
      have nonzero := fun (k : FiniteRatio) (v : Nat → FiniteRatio)
          (hk : Not (k.Equivalent zero)) (hv : Not ((normSq n v).Equivalent zero))
          (e : (normSq n (scale k v)).Equivalent zero) =>
        (mul_eq_zero_iff.mp (law.trans (law.symm (length k v)) e)).elim
          (fun e => (mul_eq_zero_iff.mp e).elim hk hk) hv
      law.trans (gram_closed n _ _ _ (nonzero k a hk ha) (nonzero l b hl hb) (nonzero m c hm hc))
        (law.trans
          (law.sub_congr
            (law.add_congr (law.refl one)
              (law.mul_congr (law.refl rationalRing.two) (loop_scale n a b c k l m hk hl hm)))
            (law.add_congr (law.add_congr (overlap_scale n a b k l hk hl)
              (overlap_scale n b c l m hl hm)) (overlap_scale n c a m k hm hk)))
          (law.symm (gram_closed n a b c ha hb hc))))

/-- The squared length of a rational vector is nonnegative. -/
theorem zero_le_normSq (n : Nat) (v : Nat → FiniteRatio) : Le zero (normSq n v) :=
  Nat.rec (motive := fun n => Le zero (normSq n v)) (le_refl zero)
    (fun i ih => LagrangeSchur.rational_square_domain.add_mem (normSq i v) (v i).square ih
      (LagrangeSchur.rational_square_domain.square_mem (v i))) n

/-- A rational vector with a nonzero coordinate has nonzero length. -/
theorem normSq_ne_zero (n : Nat) (v : Nat → FiniteRatio) (i : Nat) (hi : Nat.lt i n)
    (h : Not ((v i).Equivalent zero)) : Not ((normSq n v).Equivalent zero) :=
  have split := fun (m : Nat) (e : (normSq m.succ v).Equivalent zero) =>
    LagrangeSchur.rational_square_domain.split (normSq m v) (v m).square (zero_le_normSq m v)
      (LagrangeSchur.rational_square_domain.square_mem (v m)) e
  Nat.le.rec (motive := fun m _ => Not ((normSq m v).Equivalent zero))
    (fun e => (mul_eq_zero_iff.mp (split i e).right).elim h h)
    (fun {m} _ ih e => ih (split m e).left) hi

/-! ### Integer vectors with four coordinates -/

/-- The four coordinates of an integer quaternion as a rational vector. -/
def coordinates (a : Quad4) : Nat → FiniteRatio := fun i =>
  Nat.rec (ofInt a.w) (fun i _ => Nat.rec (ofInt a.x) (fun i _ => Nat.rec (ofInt a.y)
    (fun _ _ => ofInt a.z) i) i) i

/-- The dimension of the space of integer quaternions. -/
abbrev four : Nat := Nat.zero.succ.succ.succ.succ

private theorem dot_coordinates (a b : Quad4) :
    (dot four (coordinates a) (coordinates b)).Equivalent (ofInt (a.dot b)) :=
  let W := (ofInt a.w).mul (ofInt b.w)
  let X := (ofInt a.x).mul (ofInt b.x)
  let Y := (ofInt a.y).mul (ofInt b.y)
  let Z := (ofInt a.z).mul (ofInt b.z)
  have sum : ∀ x y : Int, ((ofInt x).add (ofInt y)).Equivalent (ofInt (x.add y)) :=
    fun x y => IntRatio.value_add_same x y Nat.zero.succ
  have parts : ((W.add X).add (Y.add Z)).Equivalent (ofInt (a.dot b)) :=
    law.trans (law.add_congr (sum (a.w.mul b.w) (a.x.mul b.x)) (sum (a.y.mul b.y) (a.z.mul b.z)))
      (sum _ _)
  law.trans (prove rationalRing law
      (.cons W (.cons X (.cons Y (.cons Z (Variables.nil rationalRing)))))
      ((((Expr.zero.add e0).add e1).add e2).add e3) ((e0.add e1).add (e2.add e3)) rfl)
    parts

private theorem quotient_value (a : Int) (d : Nat) (h : Not (Eq d Nat.zero)) :
    IntRatio.Equivalent ((ofInt a).mul (ofInt (Int.ofNat d)).inv).toRatio (IntRatio.value a d) :=
  (Nat.rec (motive := fun d => Not (Eq d Nat.zero) → IntRatio.Equivalent
      ((ofInt a).mul (ofInt (Int.ofNat d)).inv).toRatio (IntRatio.value a d))
    (fun h => False.elim (h rfl))
    (fun k _ _ => Eq.map₂ Int.mul (Int.mul_one a)
      ((IntRatio.denominator_mul Nat.zero k).trans (Int.one_mul (IntRatio.denominator k))).symm)
    d) h

private theorem quotient_congr {x y : FiniteRatio} (a : Int) (d : Nat)
    (h : Not (Eq d Nat.zero)) (hx : x.Equivalent (ofInt a))
    (hy : y.Equivalent (ofInt (Int.ofNat d))) :
    IntRatio.Equivalent (x.mul y.inv).toRatio (IntRatio.value a d) :=
  have same : (x.mul y.inv).Equivalent ((ofInt a).mul (ofInt (Int.ofNat d)).inv) :=
    law.mul_congr hx (inv_congr hy)
  IntRatio.Equivalent.trans same (quotient_value a d h)

private theorem length_coordinates (a : Quad4) :
    (normSq four (coordinates a)).Equivalent (ofInt (Int.ofNat a.normSq)) :=
  Eq.subst (motive := fun t => (normSq four (coordinates a)).Equivalent (ofInt t))
    a.normSq_cast.symm (dot_coordinates a a)

/-- On nonzero integer quaternions the invariant of rational vectors is the fraction
`bargmann3`. -/
theorem loop_coordinates (a b c : Quad4) (ha : Not (Eq a Quad4.zero))
    (hb : Not (Eq b Quad4.zero)) (hc : Not (Eq c Quad4.zero)) :
    IntRatio.Equivalent (loop four (coordinates a) (coordinates b) (coordinates c)).toRatio
      (bargmann3 a b c) :=
  have product := fun {x y : FiniteRatio} {s t : Int} (hx : x.Equivalent (ofInt s))
      (hy : y.Equivalent (ofInt t)) =>
    (law.mul_congr hx hy : (x.mul y).Equivalent (ofInt (s.mul t)))
  quotient_congr _ _
    (nat_mul_ne_zero (nat_mul_ne_zero (a.normSq_ne_zero ha) (b.normSq_ne_zero hb))
      (c.normSq_ne_zero hc))
    (product (product (dot_coordinates a b) (dot_coordinates b c)) (dot_coordinates c a))
    (product (product (length_coordinates a) (length_coordinates b)) (length_coordinates c))

/-- On nonzero integer quaternions the squared overlap of rational vectors is the fraction
`kappa`. -/
theorem overlap_coordinates (a b : Quad4) (ha : Not (Eq a Quad4.zero))
    (hb : Not (Eq b Quad4.zero)) :
    IntRatio.Equivalent (overlap four (coordinates a) (coordinates b)).toRatio (kappa a b) :=
  have product := fun {x y : FiniteRatio} {s t : Int} (hx : x.Equivalent (ofInt s))
      (hy : y.Equivalent (ofInt t)) =>
    (law.mul_congr hx hy : (x.mul y).Equivalent (ofInt (s.mul t)))
  quotient_congr _ _ (nat_mul_ne_zero (a.normSq_ne_zero ha) (b.normSq_ne_zero hb))
    (product (dot_coordinates a b) (dot_coordinates a b))
    (product (length_coordinates a) (length_coordinates b))

/-- For nonzero integer quaternions the trace of the product of the three rational projections is
the fraction `bargmann3`. -/
theorem trace_projection_coordinates (a b c : Quad4) (ha : Not (Eq a Quad4.zero))
    (hb : Not (Eq b Quad4.zero)) (hc : Not (Eq c Quad4.zero)) :
    IntRatio.Equivalent (trace rationalRing four (product rationalRing four
      (product rationalRing four (projection four (coordinates a))
        (projection four (coordinates b)))
      (projection four (coordinates c)))).toRatio (bargmann3 a b c) :=
  IntRatio.Equivalent.trans
    (trace_projection_triple four (coordinates a) (coordinates b) (coordinates c))
    (loop_coordinates a b c ha hb hc)

end Omega.Geometry.BargmannGram.RankOne

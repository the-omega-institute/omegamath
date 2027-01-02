/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Shifts
public import OmegaMath.Calculus.Functions.Arctangent.Circle

/-!
Omega original.

The addition formula `arctan x + arctan y = arctan z` for `x y < 1` and `z (1 - x y) = x + y`.
First `x`, `y` and `z` are rational: for a fixed `y` the function `t ↦ arctan((t + y) / (1 - t y))`
has the derivative `1 / (1 + t²)`, so it differs from `arctan t` by its value at zero, which is
`arctan y`. Then the three arguments are convergent sequences.
-/

noncomputable section

@[expose] public section

namespace Omega.Arctangent

open Omega.Polynomial (Variables Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap AvoidsZero point inside_trans inside_refl)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws)
open RatioInterval.Sequence (const Convergent convergent_const overlap_trans_of_convergent)
open RatioInterval.Sequence (AtMost Precedes)
open Integral (StreamExtension)
open Integral.StreamExtension (constant identity)

variable {D E F K : RatioInterval}

/-! ### The function `(t + y) / (1 - t y)` -/

/-- The function `1 - t y` on `K`. -/
def sumDenominator (K : RatioInterval) (y : FiniteRatio) : StreamExtension K :=
  (constant K one).add ((identity K).smul y).neg

/-- The value of the function at a rational number `t` is `1 - y t`. -/
theorem hasValue_sumDenominator (y t : FiniteRatio) :
    (sumDenominator K y).HasValue t (one.sub (y.mul t)) :=
  (StreamExtension.hasValue_constant one t).add
    ((StreamExtension.hasValue_identity t).smul y).neg

/-- The derivative of `1 - t y` is `-y`. -/
theorem primitive_sumDenominator (K : RatioInterval) (y : FiniteRatio) :
    (constant K y.neg).Primitive (sumDenominator K y).value K :=
  have i := inside_refl K
  have raw : ((constant K zero).add ((constant K one).smul y).neg).Primitive
      (sumDenominator K y).value K :=
    StreamExtension.Primitive.add i (StreamExtension.primitive_constant K one)
      ((StreamExtension.primitive_identity K).smul y
        (fun t _ _ => RatioInterval.ordered_point t)).neg
  raw.of_hasValue i i (fun _ ht => (sumDenominator K y).convergent_value ht)
    (fun t _ => (StreamExtension.hasValue_constant zero t).add
      ((StreamExtension.hasValue_constant one t).smul y).neg)
    (fun t _ => StreamExtension.hasValue_constant y.neg t)
    (fun _ _ => prove rationalRing rationalRingLaws (.cons y (.nil rationalRing))
      (Expr.zero.add (e0.mul .one).neg) e0.neg rfl)

section Quotient

variable (y : FiniteRatio) (R : RatioInterval) (o : Ordered R) (a : AvoidsZero R)

/-- The function `(t + y) / (1 - t y)` on `K`, where `R` is an interval without zero for the values
of the denominator. -/
def quotient (K : RatioInterval) : StreamExtension K :=
  ((identity K).add (constant K y)).mul ((sumDenominator K y).reciprocalOf R o a)

variable {y R o a}

/-- The value of the function at a rational number `t`. -/
theorem hasValue_quotient (h : ∀ t, Inside (point t) K → Inside (point (one.sub (y.mul t))) R)
    {t : FiniteRatio} (ht : Inside (point t) K) :
    (quotient y R o a K).HasValue t ((t.add y).mul (one.sub (y.mul t)).inv) :=
  ((StreamExtension.hasValue_identity t).add (StreamExtension.hasValue_constant y t)).mul
    ((hasValue_sumDenominator y t).reciprocalOf (inside_refl K)
      (StreamExtension.staysIn_of_hasValue (fun u _ => hasValue_sumDenominator y u) h) ht (h t ht))

/-- The derivative of `(t + y) / (1 - t y)` by the rules for products and reciprocals. -/
def quotientRate (y : FiniteRatio) (R : RatioInterval) (o : Ordered R) (a : AvoidsZero R)
    (K : RatioInterval) : StreamExtension K :=
  let q := (sumDenominator K y).reciprocalOf R o a
  (((constant K one).add (constant K zero)).mul q).add
    (((identity K).add (constant K y)).mul ((q.mul q).neg.mul (constant K y.neg)))

/-- The derivative of `(t + y) / (1 - t y)`. -/
theorem primitive_quotient (h : ∀ t, Inside (point t) K → Inside (point (one.sub (y.mul t))) R) :
    (quotientRate y R o a K).Primitive (quotient y R o a K).value K :=
  have i := inside_refl K
  StreamExtension.Primitive.mul i
    (StreamExtension.Primitive.add i (StreamExtension.primitive_identity K)
      (StreamExtension.primitive_constant K y))
    ((primitive_sumDenominator K y).reciprocalOf i o a
      (StreamExtension.staysIn_of_hasValue (fun u _ => hasValue_sumDenominator y u) h))

/-- The value of the derivative at a rational number `t`. -/
theorem hasValue_quotientRate
    (h : ∀ t, Inside (point t) K → Inside (point (one.sub (y.mul t))) R) {t : FiniteRatio}
    (ht : Inside (point t) K) :
    let q := (one.sub (y.mul t)).inv
    (quotientRate y R o a K).HasValue t (((one.add zero).mul q).add
      ((t.add y).mul ((q.mul q).neg.mul y.neg))) :=
  have v := (hasValue_sumDenominator y t).reciprocalOf (o := o) (a := a) (inside_refl K)
    (StreamExtension.staysIn_of_hasValue (fun u _ => hasValue_sumDenominator y u) h) ht (h t ht)
  (((StreamExtension.hasValue_constant one t).add (StreamExtension.hasValue_constant zero t)).mul
    v).add (((StreamExtension.hasValue_identity t).add (StreamExtension.hasValue_constant y t)).mul
      ((v.mul v).neg.mul (StreamExtension.hasValue_constant y.neg t)))

end Quotient

private theorem rate_identity {t y q : FiniteRatio}
    (h : Equivalent ((one.sub (y.mul t)).mul q) one) :
    Equivalent ((((one.add zero).mul q).add ((t.add y).mul ((q.mul q).neg.mul y.neg))).mul
      (onePlus t)) (onePlus ((t.add y).mul q)) :=
  proveOf rationalRingLaws (.cons t (.cons y (.cons q (.nil rationalRing))))
    ((((Expr.one.add .zero).mul e2).add ((e0.add e1).mul ((e2.mul e2).neg.mul e1.neg))).mul
      (.add .one (e0.mul e0)))
    (.add .one (((e0.add e1).mul e2).mul ((e0.add e1).mul e2)))
    (((Expr.one.sub (e1.mul e0)).mul e2).add
      (Expr.one.sub (e2.mul (.add .one (e0.mul e0)))))
    ((Expr.one.sub (e1.mul e0)).mul e2) .one h rfl

private theorem inv_mul_eq {g A B : FiniteRatio} (hA : Lt zero A) (hB : Lt zero B)
    (h : Equivalent (g.mul B) A) : Equivalent (A.inv.mul g) B.inv :=
  have uA := FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hA)
  have uB := FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hB)
  let vars := Variables.cons g (.cons A (.cons B (.cons A.inv (.cons B.inv (.nil rationalRing)))))
  have first : Equivalent ((A.inv.mul g).mul B) one :=
    proveOf₂ rationalRingLaws vars ((e3.mul e0).mul e2) .one e3 (e0.mul e2) e1
      .one (e1.mul e3) .one h uA rfl
  proveOf₂ rationalRingLaws vars (e3.mul e0) e4 (e3.mul e0).neg (e2.mul e4) .one
    e4 ((e3.mul e0).mul e2) .one uB first rfl

/-! ### Rational arguments -/

/-- If `1 - t y` has its values in an interval without zero for every `t` in an interval `K` that
contains zero and `x`, then `arctan((x + y) / (1 - x y)) = arctan x + arctan y`. -/
private theorem add_on {x y z : FiniteRatio} {R : RatioInterval} (o : Ordered R)
    (a : AvoidsZero R) (oK : Ordered K) (h0 : Inside (point zero) K) (hK : Inside (point x) K)
    (h : ∀ t, Inside (point t) K → Inside (point (one.sub (y.mul t))) R)
    (hx : Inside (point x) D) (hy : Inside (point y) E) (hz : Inside (point z) F)
    (e : Equivalent ((x.add y).mul (one.sub (y.mul x)).inv) z) :
    RatioInterval.Sequence.Overlap ((arctan F).value z)
      (RatioInterval.Sequence.add ((arctan D).value x) ((arctan E).value y)) :=
  have i := inside_refl K
  let g := quotient y R o a K
  let G := (g.map Nat.zero).toFun K
  let f (t : FiniteRatio) : FiniteRatio := (t.add y).mul (one.sub (y.mul t)).inv
  have value (t : FiniteRatio) (ht : Inside (point t) K) : g.HasValue t (f t) :=
    hasValue_quotient h ht
  have stays : g.StaysIn K G := g.staysIn_of_level i Nat.zero (inside_refl G)
  have inG (t : FiniteRatio) (ht : Inside (point t) K) : Inside (point (f t)) G :=
    inside_trans (I := point (f t)) (J := g.value t Nat.zero)
      (And.intro (value t ht Nat.zero).left (value t ht Nat.zero).right)
      (g.inside_whole (RatioInterval.ordered_point t) ht Nat.zero)
  let w : Ordered K → Ordered G := fun _ => (g.map Nat.zero).ordered K oK i
  let U := (arctan G).compose g w
  have nonzero (t : FiniteRatio) (ht : Inside (point t) K) :
      Not (Equivalent (one.sub (y.mul t)) zero) := fun z0 =>
    have r := h t ht
    a.elim
      (fun p => FiniteRatio.ne_zero_of_pos (FiniteRatio.lt_of_lt_of_le p.left r.left) z0)
      (fun p => FiniteRatio.ne_zero_of_pos (FiniteRatio.neg_pos_of_neg
        (FiniteRatio.lt_of_le_of_lt r.right p.right))
        (equivalent_trans (FiniteRatio.neg_congr z0) FiniteRatio.neg_zero))
  have raw : (((slope G).compose g w).mul (quotientRate y R o a K)).Primitive U.value K :=
    (primitive_arctan G).compose (primitive_quotient h) i stays w
  have derivative : (slope K).Primitive U.value K :=
    raw.of_hasValue i i (fun _ ht => U.convergent_value ht)
      (fun t ht => ((value t ht).compose (hasValue_slope (inG t ht)) i stays ht (inG t ht)).mul
        (hasValue_quotientRate h ht)) (fun _ ht => hasValue_slope ht)
      (fun t ht => inv_mul_eq (onePlus_pos (f t)) (onePlus_pos t)
        (rate_identity (FiniteRatio.mul_inv_cancel_of_ne (nonzero t ht))))
  have cy := (arctan E).convergent_value hy
  have other : (slope K).Primitive
      (fun t => RatioInterval.Sequence.add ((arctan K).value t) ((arctan E).value y)) K :=
    (primitive_arctan K).add_constant cy.ordered
  have atU {t u : FiniteRatio} {H : RatioInterval} (ht : Inside (point t) K)
      (hu : Inside (point u) H) (q : Equivalent (f t) u) :
      RatioInterval.Sequence.Overlap (U.value t) ((arctan H).value u) :=
    overlap_trans_of_convergent (U.nested_value ht) ((arctan G).convergent_value (inG t ht))
      ((arctan H).nested_value hu) ((value t ht).overlap_compose i stays ht (inG t ht))
      (fun n => overlap_arctan G H (RatioInterval.ordered_point _) (RatioInterval.ordered_point _)
        (inG t ht) hu (RatioInterval.Sequence.overlap_const q n) n n)
  have f0 : Equivalent (f zero) y :=
    have unit : Equivalent (one.sub (y.mul zero)) one :=
      prove rationalRing rationalRingLaws (.cons y (.nil rationalRing))
        (Expr.one.sub (e0.mul .zero)) .one rfl
    equivalent_trans (FiniteRatio.mul_congr (rationalRingLaws.zero_add y)
      (equivalent_trans (FiniteRatio.inv_congr unit) FiniteRatio.inv_one))
      (rationalRingLaws.mul_one y)
  have start : RatioInterval.Sequence.Overlap (U.value zero)
      (RatioInterval.Sequence.add ((arctan K).value zero) ((arctan E).value y)) :=
    have shifted : RatioInterval.Sequence.Overlap ((arctan E).value y)
        (RatioInterval.Sequence.add ((arctan K).value zero) ((arctan E).value y)) :=
      let A : ConvergentSequence := (arctan K).element h0
      let B : ConvergentSequence := (arctan E).element hy
      proveOf convergentRingLaws (.cons A (.cons B (.nil convergentRing))) e1 (e0.add e1)
        (.neg .one) e0 .zero (hasValue_arctan_zero (D := K)) rfl
    overlap_trans_of_convergent (U.nested_value h0) cy
      (((arctan K).convergent_value h0).add cy).nested (atU h0 hy f0) shifted
  have meet : RatioInterval.Sequence.Overlap (U.value x)
      (RatioInterval.Sequence.add ((arctan K).value x) ((arctan E).value y)) :=
    StreamExtension.Primitive.determined i (fun _ ht => U.convergent_value ht)
      (fun _ ht => ((arctan K).convergent_value ht).add cy) derivative other h0 hK start
  have cK := ((arctan K).convergent_value hK).add cy
  have nF := (arctan F).nested_value hz
  have nD := (((arctan D).convergent_value hx).add cy).nested
  overlap_trans_of_convergent nF (U.convergent_value hK) nD
    (RatioInterval.Sequence.overlap_symm (atU hK hz e))
    (overlap_trans_of_convergent (U.nested_value hK) cK nD meet
      (RatioInterval.Sequence.overlap_add (overlap_arctan_value hK hx)
        (RatioInterval.Sequence.overlap_self_iff.mpr cy.ordered)))

private theorem sub_le_sub {u v : FiniteRatio} (h : Le u v) : Le (one.sub v) (one.sub u) :=
  FiniteRatio.add_le_add_left (FiniteRatio.neg_le_neg h) one

private theorem product_le {x y t : FiniteRatio}
    (ht : Or (And (Le zero t) (Le t x)) (And (Le x t) (Le t zero))) :
    Or (Le (y.mul t) zero) (Le (y.mul t) (y.mul x)) :=
  have z : Equivalent (y.mul zero) zero := rationalRingLaws.mul_zero y
  (FiniteRatio.le_total zero y).elim
    (fun p => ht.elim (fun u => Or.inr (FiniteRatio.mul_le_mul_of_nonneg_left p u.right))
      (fun u => Or.inl (FiniteRatio.le_congr (equivalent_refl _) z
        (FiniteRatio.mul_le_mul_of_nonneg_left p u.right))))
    (fun p => ht.elim (fun u => Or.inl (FiniteRatio.le_congr (equivalent_refl _) z
        (FiniteRatio.mul_le_mul_of_nonpos_left p u.left)))
      (fun u => Or.inr (FiniteRatio.mul_le_mul_of_nonpos_left p u.left)))

/-- `arctan x + arctan y = arctan z` for rational `x`, `y` and `z` with `x y < 1` and
`z (1 - x y) = x + y`. The three domains are arbitrary. -/
theorem arctan_add_rational {x y z : FiniteRatio} (h : Lt (x.mul y) one)
    (e : Equivalent (z.mul (one.sub (x.mul y))) (x.add y)) (hx : Inside (point x) D)
    (hy : Inside (point y) E) (hz : Inside (point z) F) :
    RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.add ((arctan D).value x) ((arctan E).value y))
      ((arctan F).value z) :=
  let d := one.sub (y.mul x)
  have swap : Equivalent (x.mul y) (y.mul x) := rationalRingLaws.mul_comm x y
  have pd : Lt zero d := FiniteRatio.sub_pos_iff.mpr
    (FiniteRatio.lt_congr swap (equivalent_refl one) h)
  have quotient_eq : Equivalent ((x.add y).mul d.inv) z :=
    have u := FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos pd)
    proveOf₂ rationalRingLaws
      (.cons x (.cons y (.cons z (.cons d.inv (.nil rationalRing)))))
      ((e0.add e1).mul e3) e2 e3.neg (e2.mul (Expr.one.sub (e0.mul e1))) (e0.add e1)
      e2 ((Expr.one.sub (e1.mul e0)).mul e3) .one e u rfl
  have all (K : RatioInterval) (oK : Ordered K) (h0 : Inside (point zero) K)
      (hK : Inside (point x) K) (b : ∀ t, Inside (point t) K →
        Or (And (Le zero t) (Le t x)) (And (Le x t) (Le t zero))) :
      RatioInterval.Sequence.Overlap ((arctan F).value z)
        (RatioInterval.Sequence.add ((arctan D).value x) ((arctan E).value y)) :=
    let R : RatioInterval := ⟨FiniteRatio.min one d, one.add (y.abs.mul K.magnitude)⟩
    have large : Le one R.upper := FiniteRatio.le_congr (rationalRingLaws.add_zero one)
      (equivalent_refl _) (FiniteRatio.add_le_add_left (FiniteRatio.mul_nonneg
        (FiniteRatio.abs_nonneg y) (RatioInterval.magnitude_nonneg K)) one)
    have o : Ordered R := FiniteRatio.le_trans (FiniteRatio.min_le_left one d) large
    have positive : Lt zero R.lower :=
      FiniteRatio.min_elim (Lt zero) FiniteRatio.zero_lt_one pd
    have a : AvoidsZero R := Or.inl (And.intro positive (FiniteRatio.lt_of_lt_of_le positive o))
    add_on o a oK h0 hK (fun t ht => And.intro
      ((product_le (y := y) (b t ht)).elim
        (fun l => FiniteRatio.le_trans (FiniteRatio.min_le_left one d)
          (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent (FiniteRatio.sub_zero one))
            (sub_le_sub l)))
        (fun l => FiniteRatio.le_trans (FiniteRatio.min_le_right one d) (sub_le_sub l)))
      (FiniteRatio.add_le_add_left (FiniteRatio.le_trans (FiniteRatio.neg_le_abs _)
        (FiniteRatio.le_congr (equivalent_symm (FiniteRatio.abs_mul y t)) (equivalent_refl _)
          (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.abs_nonneg y)
            (RatioInterval.abs_le_magnitude ((RatioInterval.mem_iff_of_ordered oK).mpr ht)))))
        one)) hx hy hz quotient_eq
  RatioInterval.Sequence.overlap_symm ((FiniteRatio.le_total zero x).elim
    (fun l => all ⟨zero, x⟩ l (RatioInterval.Sequence.left_inside l)
      (RatioInterval.Sequence.right_inside l) (fun _ ht => Or.inl ht))
    (fun l => all ⟨x, zero⟩ l (RatioInterval.Sequence.right_inside l)
      (RatioInterval.Sequence.left_inside l) (fun _ ht => Or.inr ht)))

/-! ### Convergent sequences as arguments -/

section Sequences

variable {x y z : Nat → RatioInterval}

private theorem overlap_later {u : Nat → RatioInterval} (cu : Convergent u) (N : Nat) :
    RatioInterval.Sequence.Overlap u
      (RatioInterval.Sequence.sample (RatioInterval.Sequence.shift N) u) := fun n =>
  RatioInterval.overlap_symm (RatioInterval.overlap_of_inside (cu.ordered (n.add N))
    (inside_refl _) (cu.nested n (n.add N) (Nat.le_add_right n N)))

/-- `arctan x + arctan y = arctan z` for convergent sequences `x`, `y` and `z` with `x y < 1` and
`z (1 - x y) = x + y`. The three domains are arbitrary. -/
theorem arctan_add (cx : Convergent x) (cy : Convergent y) (cz : Convergent z)
    (hx : ∀ n, Inside (x n) D) (hy : ∀ n, Inside (y n) E) (hz : ∀ n, Inside (z n) F)
    (h : Precedes (RatioInterval.Sequence.mul x y) (const one))
    (e : RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.mul z (RatioInterval.Sequence.add (const one)
        (RatioInterval.Sequence.neg (RatioInterval.Sequence.mul x y))))
      (RatioInterval.Sequence.add x y)) :
    RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.add ((arctan D).along x) ((arctan E).along y))
      ((arctan F).along z) :=
  h.elim fun N hN =>
    let s := RatioInterval.Sequence.sample (RatioInterval.Sequence.shift N)
    let d := RatioInterval.Sequence.add (const one)
      (RatioInterval.Sequence.neg (RatioInterval.Sequence.mul x y))
    have later (n : Nat) : Nat.le n ((RatioInterval.Sequence.shift N) n) := Nat.le_add_right n N
    have cs {u : Nat → RatioInterval} (cu : Convergent u) : Convergent (s u) :=
      cu.sample (RatioInterval.Sequence.shift_monotone N) later
    have cd : Convergent d := (convergent_const one).add (cx.mul cy).neg
    have pd : Lt zero (d N).lower := FiniteRatio.sub_pos_iff.mpr hN
    have aE : AvoidsZero (d N) := SquareRoot.avoidsZero_of_pos (cd.ordered N) pd
    have inE (n : Nat) : Inside (s d n) (d N) :=
      cd.nested N (n.add N) (Nat.le_add_left N n)
    let i := (StreamExtension.reciprocal (d N) aE).along (s d)
    have ci : Convergent i := (StreamExtension.reciprocal (d N) aE).convergent_along (cs cd) inE
    let w := RatioInterval.Sequence.mul (RatioInterval.Sequence.add (s x) (s y)) i
    have cw : Convergent w := ((cs cx).add (cs cy)).mul ci
    have iw (n : Nat) : Inside (w n) (w Nat.zero) := cw.nested Nat.zero n (Nat.zero_le n)
    let p (n : Nat) : FiniteRatio := (x n).lower
    let q (n : Nat) : FiniteRatio := (y n).lower
    let c (n : Nat) : FiniteRatio := one.sub ((p n).mul (q n))
    have ap : RatioInterval.Sequence.Approximates p (s x) :=
      (RatioInterval.Sequence.Approximates.lower cx.ordered cx.nested).sample _
    have aq : RatioInterval.Sequence.Approximates q (s y) :=
      (RatioInterval.Sequence.Approximates.lower cy.ordered cy.nested).sample _
    have ac : RatioInterval.Sequence.Approximates c (s d) :=
      (RatioInterval.Sequence.Approximates.const one).add (ap.mul aq).neg
    have away : RatioInterval.Sequence.AvoidsZero (s d) := fun n =>
      Integral.avoidsZero_of_inside_avoidsZero aE (cd.ordered (n.add N)) (inE n)
    have ar : RatioInterval.Sequence.Approximates
        (fun n => ((p n).add (q n)).mul (c n).inv) w := (ap.add aq).mul (ac.inv away)
    have main : RatioInterval.Sequence.Overlap
        (RatioInterval.Sequence.add ((arctan D).along (s x)) ((arctan E).along (s y)))
        ((arctan (w Nat.zero)).along w) := fun n =>
      (ap n).elim fun k1 h1 => (aq n).elim fun k2 h2 => (ar n).elim fun k3 h3 =>
        (ac n).elim fun k4 h4 =>
          let k := Nat.max (Nat.max k1 k2) (Nat.max k3 k4)
          have i1 := h1 k (Nat.le_trans (Nat.le_max_left k1 k2) (Nat.le_max_left _ _))
          have i2 := h2 k (Nat.le_trans (Nat.le_max_right k1 k2) (Nat.le_max_left _ _))
          have i3 := h3 k (Nat.le_trans (Nat.le_max_left k3 k4) (Nat.le_max_right _ _))
          have i4 := h4 k (Nat.le_trans (Nat.le_max_right k3 k4) (Nat.le_max_right _ _))
          have pc : Lt zero (c k) := FiniteRatio.lt_of_lt_of_le pd (inside_trans i4 (inE n)).left
          have u := FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos pc)
          have eq : Equivalent ((((p k).add (q k)).mul (c k).inv).mul (c k)) ((p k).add (q k)) :=
            proveOf rationalRingLaws
              (.cons ((p k).add (q k)) (.cons (c k) (.cons (c k).inv (.nil rationalRing))))
              ((e0.mul e2).mul e1) e0 e0 (e1.mul e2) .one u rfl
          have ox := RatioInterval.ordered_point (p k)
          have oy := RatioInterval.ordered_point (q k)
          have small : Lt ((p k).mul (q k)) one := FiniteRatio.sub_pos_iff.mp pc
          RatioInterval.Sequence.overlap_mono
            (arctan_add_rational small eq (inside_trans i1 (hx _)) (inside_trans i2 (hy _))
              (inside_trans i3 (iw n)) n)
            (RatioInterval.inside_add (((arctan D).map n).inside _ _ ox i1 (hx _))
              (((arctan E).map n).inside _ _ oy i2 (hy _)))
            (((arctan (w Nat.zero)).map n).inside _ _ (RatioInterval.ordered_point _) i3 (iw n))
    let X : ConvergentSequence := ⟨s x, cs cx⟩
    let Y : ConvergentSequence := ⟨s y, cs cy⟩
    let Z : ConvergentSequence := ⟨s z, cs cz⟩
    let I : ConvergentSequence := ⟨i, ci⟩
    have unit : convergentRing.eqv (convergentRing.mul (convergentRing.add convergentRing.one
        (convergentRing.neg (convergentRing.mul X Y))) I) convergentRing.one := fun n =>
      (RatioInterval.overlap_mul_inv_one_iff (s d n)).mpr (fun z =>
        FiniteRatio.ne_zero_of_pos (FiniteRatio.lt_of_lt_of_le pd (inE n).left) z.left)
    have given : convergentRing.eqv (convergentRing.mul Z (convergentRing.add convergentRing.one
        (convergentRing.neg (convergentRing.mul X Y)))) (convergentRing.add X Y) :=
      fun n => e (n.add N)
    have same : convergentRing.eqv (convergentRing.mul (convergentRing.add X Y) I) Z :=
      proveOf₂ convergentRingLaws
        (.cons X (.cons Y (.cons Z (.cons I (.nil convergentRing)))))
        ((e0.add e1).mul e3) e2 e3.neg (e2.mul (.add .one (e0.mul e1).neg)) (e0.add e1)
        e2 ((Expr.one.add (e0.mul e1).neg).mul e3) .one given unit rfl
    have zl := overlap_later cz N
    have near : RatioInterval.Sequence.Overlap w z := overlap_trans_of_convergent cw.nested
      (cs cz) cz.nested same (RatioInterval.Sequence.overlap_symm zl)
    have first : RatioInterval.Sequence.Overlap
        (RatioInterval.Sequence.add ((arctan D).along x) ((arctan E).along y))
        (RatioInterval.Sequence.add ((arctan D).along (s x)) ((arctan E).along (s y))) :=
      RatioInterval.Sequence.overlap_add
        (overlap_arctan_along cx.ordered (cs cx).ordered hx (fun _ => hx _) (overlap_later cx N))
        (overlap_arctan_along cy.ordered (cs cy).ordered hy (fun _ => hy _) (overlap_later cy N))
    have cD := ((arctan D).convergent_along cx hx).add ((arctan E).convergent_along cy hy)
    have cM := ((arctan D).convergent_along (cs cx) (fun _ => hx _)).add
      ((arctan E).convergent_along (cs cy) (fun _ => hy _))
    have cW := (arctan (w Nat.zero)).convergent_along cw iw
    have cF := (arctan F).convergent_along cz hz
    overlap_trans_of_convergent cD.nested cM cF.nested first
      (overlap_trans_of_convergent cM.nested cW cF.nested main
        (overlap_arctan_along cw.ordered cz.ordered iw hz near))

end Sequences

end Omega.Arctangent

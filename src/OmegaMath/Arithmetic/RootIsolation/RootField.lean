/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.SignAtRoot

/-!
Omega original.

Exact arithmetic at a real root. The polynomials with rational coefficients, two of them identified
when they have the same value at a real number `x`, form a commutative ring. When `x` is the root of
a computed interval of a polynomial with simple roots, they form a field. Its test for zero reads
two signs at the rational endpoints of the interval, and its inverse is computed by the extended
Euclidean algorithm.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open Polynomial (Expr Variables)
open CoeffList (Same)
open CommRingOps (Divides Comaximal)
open FiniteRatio (Le Lt Equivalent zero one lt_iff_not_le)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval.Sequence (IsDyadic Overlap)

private def e (i : Nat) : Expr := .var i

private def four (a b c d : List FiniteRatio) : Variables (List FiniteRatio) :=
  .cons a (.cons b (.cons c (.cons d (.nil polynomials))))

/-! ### Polynomials at a real number -/

/-- The polynomials have the same value at the real number `x`: their difference vanishes there. -/
def EqualAt (x : Nat → RatioInterval) (a b : List FiniteRatio) : Prop :=
  IsRoot (polynomials.sub a b) x

/-- The operations on polynomials, with equality of the values at `x`. -/
def valuesAt (x : Nat → RatioInterval) : CommRingOps (List FiniteRatio) (EqualAt x) :=
  ⟨polynomials.constant, polynomials.add, polynomials.mul, polynomials.neg⟩

/-- Polynomials with equal coefficients have the same real roots. -/
theorem isRoot_congr {a b : List FiniteRatio} (e : Same ratios a b) (x : Nat → RatioInterval) :
    Iff (IsRoot a x) (IsRoot b x) :=
  Iff.intro (fun h => h.of_same e) (fun h => h.of_same (polynomialsLaws.symm e))

/-- Every real number is a root of the zero polynomial. -/
theorem isRoot_zero {x : Nat → RatioInterval} (hx : IsDyadic x) : IsRoot polynomials.zero x :=
  isRoot_iff_vanishes.mpr ⟨hx, fun _ hε => ⟨Nat.zero, fun _ _ y _ => FiniteRatio.le_congr
    (equivalent_symm (FiniteRatio.abs_zero (CoeffList.aeval_C ratiosLaws zero y)))
    (equivalent_refl _) hε.left⟩⟩

/-- Polynomials that are equal have the same value at every real number. -/
theorem equalAt_of_same {x : Nat → RatioInterval} (hx : IsDyadic x) {a b : List FiniteRatio}
    (h : Same ratios a b) : EqualAt x a b :=
  (isRoot_zero hx).of_same (polynomialsLaws.symm (polynomialsLaws.sub_eq_zero_iff.mpr h))

/-- A polynomial vanishes at `x` exactly when it has the value of the zero polynomial there. -/
theorem equalAt_zero_iff {x : Nat → RatioInterval} {a : List FiniteRatio} :
    Iff (EqualAt x a polynomials.zero) (IsRoot a x) :=
  have s : Same ratios (polynomials.sub a polynomials.zero) a :=
    Polynomial.prove polynomials polynomialsLaws (four a a a a) ((e 0).sub .zero) (e 0) rfl
  Iff.intro (fun h => h.of_same s) (fun h => h.of_same (polynomialsLaws.symm s))

/-- The polynomials with rational coefficients, compared by their values at a real number, form a
commutative ring. -/
theorem valuesAtLaws {x : Nat → RatioInterval} (hx : IsDyadic x) : (valuesAt x).Laws :=
  let P := polynomials
  let l := polynomialsLaws
  let R := valuesAt x
  have same : ∀ {a b}, Same ratios a b → R.eqv a b := fun h => equalAt_of_same hx h
  have combine : ∀ {a b : List FiniteRatio} (u v t : List FiniteRatio), IsRoot a x → IsRoot b x →
      Same ratios (P.add (P.mul u a) (P.mul v b)) t → IsRoot t x := fun u v _ ha hb h =>
    (ha.combination hb u v).of_same h
  CommRingOps.Laws.intro (r := R)
    (fun a => same (l.refl a))
    (fun {a b} h => combine (P.neg P.one) P.zero _ h h (Polynomial.prove P l (four a b a b)
      ((Expr.one.neg.mul ((e 0).sub (e 1))).add (Expr.zero.mul ((e 0).sub (e 1))))
      ((e 1).sub (e 0)) rfl))
    (fun {a b c} h g => combine P.one P.one _ h g (Polynomial.prove P l (four a b c a)
      ((Expr.one.mul ((e 0).sub (e 1))).add (Expr.one.mul ((e 1).sub (e 2))))
      ((e 0).sub (e 2)) rfl))
    (fun {a b c d} h g => combine P.one P.one _ h g (Polynomial.prove P l (four a b c d)
      ((Expr.one.mul ((e 0).sub (e 1))).add (Expr.one.mul ((e 2).sub (e 3))))
      (((e 0).add (e 2)).sub ((e 1).add (e 3))) rfl))
    (fun {a b c d} h g => combine c b _ h g (Polynomial.prove P l (four a b c d)
      (((e 2).mul ((e 0).sub (e 1))).add ((e 1).mul ((e 2).sub (e 3))))
      (((e 0).mul (e 2)).sub ((e 1).mul (e 3))) rfl))
    (fun {a b} h => combine (P.neg P.one) P.zero _ h h (Polynomial.prove P l (four a b a b)
      ((Expr.one.neg.mul ((e 0).sub (e 1))).add (Expr.zero.mul ((e 0).sub (e 1))))
      ((e 0).neg.sub (e 1).neg) rfl))
    (fun a b => same (l.add_comm a b)) (fun a b c => same (l.add_assoc a b c))
    (fun a => same (l.add_zero a)) (fun a => same (l.add_neg a)) (fun a b => same (l.mul_comm a b))
    (fun a b c => same (l.mul_assoc a b c)) (fun a => same (l.mul_one a))
    (fun a => same (l.mul_zero a)) (fun a b c => same (l.mul_add a b c))

/-- The constant polynomials embed the rational numbers into the values at `x`. -/
theorem C_isHom_valuesAt {x : Nat → RatioInterval} (hx : IsDyadic x) :
    ratios.IsHom (valuesAt x).toCommSemiringOps CoeffList.C :=
  have h := CoeffList.C_isRingHom rationalRingLaws
  ⟨fun _ _ e => equalAt_of_same hx (h.congr e),
    ⟨equalAt_of_same hx h.map_zero, equalAt_of_same hx h.map_one⟩,
    fun a b => equalAt_of_same hx (h.map_add a b), fun a b => equalAt_of_same hx (h.map_mul a b)⟩

/-- At a real root of a nonzero polynomial every polynomial is zero or not. -/
theorem IsRoot.decidableZero_valuesAt {p : List FiniteRatio} {x : Nat → RatioInterval}
    (h : IsRoot p x) (hp : Not (Same ratios p List.nil)) : (valuesAt x).DecidableZero := fun a =>
  (h.isRoot_or_avoidsZero hp a).elim (fun z => Or.inl (equalAt_zero_iff.mpr z))
    (fun ⟨k, away⟩ => Or.inr (fun z => (equalAt_zero_iff.mp z).not_avoidsZero k away))

/-- A product of two polynomials has the value zero at a real number only if one of the factors
has. -/
theorem noZeroDivisors_valuesAt (x : Nat → RatioInterval) :
    (valuesAt x).toCommSemiringOps.NoZeroDivisors := fun h =>
  (isRoot_mul_iff.mp (equalAt_zero_iff.mp h)).elim (fun h => Or.inl (equalAt_zero_iff.mpr h))
    (fun h => Or.inr (equalAt_zero_iff.mpr h))

/-- The polynomial one does not vanish at a real number. -/
theorem one_ne_zero_valuesAt (x : Nat → RatioInterval) :
    Not ((valuesAt x).eqv (valuesAt x).one (valuesAt x).zero) := fun h =>
  let ⟨N, hN⟩ := (equalAt_zero_iff.mp h).vanishes one.half (FiniteRatio.half_pos
    FiniteRatio.zero_lt_one)
  have small : Le one one.half := FiniteRatio.le_trans (FiniteRatio.le_abs_self one)
    (FiniteRatio.le_congr (FiniteRatio.abs_congr (value_one _)) (equivalent_refl _)
      (hN N (Nat.le_refl N) _ (RatioInterval.mem_lower _)))
  lt_iff_not_le.mp (FiniteRatio.half_pos FiniteRatio.zero_lt_one) (FiniteRatio.le_of_add_le_add_left
    (z := one.half) (FiniteRatio.le_congr (equivalent_symm (FiniteRatio.half_add_half one))
      (equivalent_symm (rationalRingLaws.add_zero _)) small))

/-! ### The field at the root of a computed interval -/

/-- Whether the function changes its sign strictly between the endpoints of the interval. -/
def changesSign (f : FiniteRatio → FiniteRatio) (I : RatioInterval) : Bool :=
  ifPos (f I.lower) (ifPos (f I.upper).neg .true .false)
    (ifPos (f I.lower).neg (ifPos (f I.upper) .true .false) .false)

/-- The Boolean test succeeds exactly at a strict change of sign. -/
theorem changesSign_iff (f : FiniteRatio → FiniteRatio) (I : RatioInterval) :
    Iff (Eq (changesSign f I) .true) (StrictSignChange f I) :=
  let l := f I.lower
  have exclude : ∀ {v w : FiniteRatio}, Le v w → Lt w v → False := fun h g => lt_iff_not_le.mp g h
  have absurd : ∀ {P : Prop}, Eq Bool.false Bool.true → P := fun h =>
    False.elim (Eq.subst (motive := fun b => Bool.rec (motive := fun _ => Prop) True False b) h
      True.intro)
  have test : ∀ {v : FiniteRatio} {P : Prop}, (Lt zero v → P) → (P → Le v zero → False) →
      Iff (Eq (ifPos v Bool.true Bool.false) .true) P := fun {v P} yes no =>
    ifPos_elim v (fun b => Iff (Eq b Bool.true) P) (fun h => ⟨fun _ => yes h, fun _ => rfl⟩)
      (fun h => ⟨fun e => absurd e, fun p => False.elim (no p h)⟩)
  ifPos_elim l (fun b => Iff (Eq b Bool.true) (StrictSignChange f I))
    (fun hl => test (fun hu => Or.inr ⟨hl, FiniteRatio.neg_of_neg_pos hu⟩) (fun c hu => c.elim
      (fun c => exclude hl.left c.left)
      (fun c => exclude hu (FiniteRatio.neg_pos_of_neg c.right))))
    (fun hl => ifPos_elim l.neg (fun b => Iff (Eq b Bool.true) (StrictSignChange f I))
      (fun nl => test (fun hu => Or.inl ⟨FiniteRatio.neg_of_neg_pos nl, hu⟩) (fun c hu => c.elim
        (fun c => exclude hu c.right) (fun c => exclude hl c.left)))
      (fun nl => ⟨fun e => absurd e, fun c => c.elim
        (fun c => False.elim (exclude nl (FiniteRatio.neg_pos_of_neg c.left)))
        (fun c => False.elim (exclude hl c.left))⟩))

/-- Whether the polynomial `a` vanishes at the root of the interval `I` of `q`. -/
def vanishesAt (q : List FiniteRatio) (I : RatioInterval) (a : List FiniteRatio) : Bool :=
  changesSign (value (gcd q a)) I

/-- The factor of `q` that remains after division by the greatest common divisor with `a`. -/
def cofactor (q a : List FiniteRatio) : List FiniteRatio := (divMod q (gcd q a)).quotient

/-- The field of the values of the polynomials with rational coefficients at the root of the
interval `I` of `q`. The inverse of `a` is the factor `u` in `u a + v h = 1`, where `h` is the part
of `q` without common factors with `a`. The inverse of zero is zero. -/
def rootField (q : List FiniteRatio) (I : RatioInterval) :
    FieldOps (List FiniteRatio) (EqualAt (rootIn q I)) :=
  ⟨valuesAt (rootIn q I), fun a => Bool.rec (motive := fun _ => List FiniteRatio)
    (extendedGcd a (cofactor q a)).left polynomials.zero (vanishesAt q I a)⟩

section Interval

variable {q : List FiniteRatio} (s : Separation q) {I : RatioInterval}
variable (member : List.Mem I (isolate q s))
include s member

/-- The Boolean test decides whether a polynomial vanishes at the root of a computed interval. -/
theorem vanishesAt_iff (a : List FiniteRatio) :
    Iff (Eq (vanishesAt q I a) .true) (EqualAt (rootIn q I) a polynomials.zero) :=
  Iff.trans (changesSign_iff (value (gcd q a)) I)
    (Iff.trans (Iff.symm (isRoot_rootIn_iff s a member)) (Iff.symm equalAt_zero_iff))

/-- The remainder of the division by `q` has the same value at the root. -/
theorem remainder_equalAt (a : List FiniteRatio) :
    EqualAt (rootIn q I) (divMod a q).remainder a :=
  let l := polynomialsLaws
  let Q := (divMod a q).quotient
  let R := (divMod a q).remainder
  have whole : Same ratios a (polynomials.add (polynomials.mul q Q) R) :=
    FieldPolynomial.divMod_eqv fieldTest rationalFieldLaws a q
  (isolate_root_unique s member).left.left.of_divides ⟨polynomials.neg Q,
    l.trans (l.sub_congr (l.refl R) whole) (Polynomial.prove polynomials l (four q Q R q)
      ((e 2).sub (((e 0).mul (e 1)).add (e 2))) ((e 0).mul (e 1).neg) rfl)⟩

/-- The test for zero in the field of the values at the root of a computed interval. Elements are
kept small by the remainder of the division by `q`. -/
def rootFieldTest : (rootField q I).ring.toCommSemiringOps.ZeroTest :=
  ⟨vanishesAt q I, fun a => (divMod a q).remainder, vanishesAt_iff s member,
    remainder_equalAt s member⟩

/-- A polynomial times its computed inverse has the value one at the root, unless it vanishes
there. -/
private theorem mul_inverse {a : List FiniteRatio}
    (ha : Not (EqualAt (rootIn q I) a polynomials.zero)) :
    EqualAt (rootIn q I) (polynomials.mul a (extendedGcd a (cofactor q a)).left)
      polynomials.one :=
  let l := polynomialsLaws
  let g := gcd q a
  let h := cofactor q a
  have root := (isolate_root_unique s member).left.left
  have spec := gcd_spec q a
  have common := (spec.right.left g).mp (Divides.refl l g)
  have product : Same ratios q (polynomials.mul g h) :=
    FieldPolynomial.eqv_mul_quotient fieldTest rationalFieldLaws common.left
  have apart : polynomials.Comaximal g h :=
    FieldPolynomial.Separable.comaximal rationalFieldLaws ⟨s.left, s.right, s.identity⟩ product
  have coprime : polynomials.Comaximal a h := apart.elim (fun u k => k.elim (fun v k =>
    let L := (extendedGcd q a).left
    let R := (extendedGcd q a).right
    ⟨polynomials.mul u R, polynomials.add (polynomials.mul (polynomials.mul u L) g) v, l.trans
      (l.trans (Polynomial.prove polynomials l
          (.cons u (.cons R (.cons a (.cons L (.cons g (.cons v (.cons h (.nil polynomials))))))))
          ((((e 0).mul (e 1)).mul (e 2)).add
            ((((((e 0).mul (e 3)).mul (e 4))).add (e 5)).mul (e 6)))
          (((e 0).mul (((e 3).mul ((e 4).mul (e 6))).add ((e 1).mul (e 2)))).add
            ((e 5).mul (e 6))) rfl)
        (l.add_congr (l.mul_congr (l.refl u) (l.trans (l.add_congr
          (l.mul_congr (l.refl L) (l.symm product)) (l.refl _)) spec.left)) (l.refl _))) k⟩))
  have one := FieldPolynomial.combination_eqv_one fieldTest rationalFieldLaws
    ((FieldPolynomial.comaximal_iff fieldTest rationalFieldLaws).mp coprime)
  have zero_h : IsRoot h (rootIn q I) := (isRoot_mul_iff.mp (root.of_same product)).elim
    (fun z => False.elim (ha (equalAt_zero_iff.mpr (isRoot_gcd_iff.mp z).right))) (fun z => z)
  let u := (extendedGcd a h).left
  let v := (extendedGcd a h).right
  zero_h.of_divides ⟨polynomials.neg v, l.trans (l.sub_congr (l.refl _) (l.symm one))
    (Polynomial.prove polynomials l (four a u v h)
      (((e 0).mul (e 1)).sub (((e 1).mul (e 0)).add ((e 2).mul (e 3)))) ((e 3).mul (e 2).neg) rfl)⟩

/-- The values of the polynomials with rational coefficients at the root of a computed interval form
a field. -/
theorem rootFieldLaws : (rootField q I).Laws :=
  let x := rootIn q I
  let F := rootField q I
  have hx : IsDyadic x := (isolate_root_unique s member).left.left.isDyadic
  have l : F.ring.Laws := valuesAtLaws hx
  have test := vanishesAt_iff s member
  have at_zero : ∀ {a}, F.ring.eqv a F.ring.zero → Eq (F.inv a) polynomials.zero := fun {a} h =>
    congrArg (Bool.rec (motive := fun _ => List FiniteRatio) (extendedGcd a (cofactor q a)).left
      polynomials.zero) ((test a).mpr h)
  have cancel : ∀ {a}, Not (F.ring.eqv a F.ring.zero) →
      F.ring.eqv (F.ring.mul a (F.inv a)) F.ring.one := fun {a} h =>
    have no : Eq (vanishesAt q I a) .false := Bool.casesOn (motive := fun b =>
        Eq (vanishesAt q I a) b → Eq (vanishesAt q I a) .false) (vanishesAt q I a) (fun e => e)
      (fun e => False.elim (h ((test a).mp e))) rfl
    have value : Eq (F.inv a) (extendedGcd a (cofactor q a)).left :=
      congrArg (Bool.rec (motive := fun _ => List FiniteRatio)
        (extendedGcd a (cofactor q a)).left polynomials.zero) no
    Eq.subst (motive := fun t => F.ring.eqv (F.ring.mul a t) F.ring.one) value.symm
      (mul_inverse s member h)
  ⟨l, fun {a b} h => ((rootFieldTest s member).zero_or_not a).elim
      (fun z => Eq.subst (motive := fun t => F.ring.eqv t (F.inv b)) (at_zero z).symm
        (Eq.subst (motive := fun t => F.ring.eqv polynomials.zero t)
          (at_zero (l.trans (l.symm h) z)).symm (l.refl _)))
      (fun z =>
        have ha := cancel z
        have hb := cancel (fun e => z (l.trans h e))
        l.trans (l.symm (l.mul_one (F.inv a)))
          (l.trans (l.mul_congr (l.refl _) (l.symm hb))
            (l.trans (l.mul_congr (l.refl _) (l.mul_congr (l.symm h) (l.refl _)))
              (l.trans (l.symm (l.mul_assoc _ _ _))
                (l.trans (l.mul_congr (l.trans (l.mul_comm _ _) ha) (l.refl _))
                  (l.one_mul _)))))),
    one_ne_zero_valuesAt x, cancel⟩

end Interval

end Omega.RatioPolynomial

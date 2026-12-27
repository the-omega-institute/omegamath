/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.NonnegativityCertificate
public import OmegaMath.Algebra.RootLists

/-!
Omega original.

Two quadratic polynomials with roots `1-h`, `3` and `1+h`, `5`. Their root differences are of first
order in `h`, while the power sums of all four roots together change only in second order. A
rational `h` is written as a quotient `m/n`, and every statement is cleared of denominators.
-/

noncomputable section

@[expose] public section

namespace Omega.SplitPair

open Geometry.BargmannGram.Polynomial (Expr)
open NonnegativityCertificate

/-- The roots `1-h`, `3` of the first polynomial for `h = m/n`, multiplied by `n`. -/
def first (m n : Int) : List Int := .cons (n.sub m) (.cons ((Int.ofNat 3).mul n) .nil)

/-- The roots `1+h`, `5` of the second polynomial for `h = m/n`, multiplied by `n`. -/
def second (m n : Int) : List Int := .cons (n.add m) (.cons ((Int.ofNat 5).mul n) .nil)

/-- The `k`-th power of an integer. -/
def power (k : Nat) (a : Int) : Int := Nat.rec Int.one (fun _ x => x.mul a) k

/-- The sum of the `k`-th powers of the entries of a list. -/
def powerSum (k : Nat) (l : List Int) : Int :=
  List.rec Int.zero (fun a _ rest => (power k a).add rest) l

private def one : Expr := .const Int.one

private def pow (k : Nat) (e : Expr) : Expr :=
  Nat.rec (motive := fun _ => Expr) one (fun _ x => x.mul e) k

/-- The product of all root differences is `-4h(4+h)(2-h)`. For `h = m/n` both sides are multiplied
by `n^4`. -/
theorem crossProduct_eq (m n : Int) :
    Eq (RootLists.crossProduct intRing (first m n) (second m n))
      ((((Int.ofNat 4).mul (m.mul n)).mul (((Int.ofNat 4).mul n).add m)).mul
        (((Int.ofNat 2).mul n).sub m)).neg :=
  let x : Expr := .var 0
  let y : Expr := .var 1
  let k := fun n : Nat => Expr.const (.ofNat n)
  let a := y.sub x
  let b := y.add x
  Expr.certify (values (.cons m (.cons n .nil)))
    (((a.sub b).mul ((a.sub ((k 5).mul y)).mul one)).mul
      (((((k 3).mul y).sub b).mul ((((k 3).mul y).sub ((k 5).mul y)).mul one)).mul one))
    ((((k 4).mul (x.mul y)).mul (((k 4).mul y).add x)).mul (((k 2).mul y).sub x)).neg rfl

/-- The first two power sums of the two lists are `4-h`, `10-2h+h^2`, `6+h` and `26+2h+h^2`. For
`h = m/n` the power sum of order `k` is multiplied by `n^k`. -/
theorem separate_powerSums (m n : Int) :
    let square := fun c : Nat => (Int.ofNat c).mul (n.mul n)
    let mixed := (Int.ofNat 2).mul (m.mul n)
    And (Eq (powerSum 1 (first m n)) (((Int.ofNat 4).mul n).sub m))
      (And (Eq (powerSum 2 (first m n)) (((square 10).sub mixed).add (m.mul m)))
        (And (Eq (powerSum 1 (second m n)) (((Int.ofNat 6).mul n).add m))
          (Eq (powerSum 2 (second m n)) (((square 26).add mixed).add (m.mul m))))) :=
  let x : Expr := .var 0
  let y : Expr := .var 1
  let env := values (.cons m (.cons n .nil))
  let k := fun n : Nat => Expr.const (.ofNat n)
  let sum := fun (j : Nat) (a b : Expr) => (pow j a).add ((pow j b).add (.const Int.zero))
  let mixed := (k 2).mul (x.mul y)
  let square := fun c : Nat => (k c).mul (y.mul y)
  ⟨Expr.certify env (sum 1 (y.sub x) ((k 3).mul y)) (((k 4).mul y).sub x) rfl,
    Expr.certify env (sum 2 (y.sub x) ((k 3).mul y)) (((square 10).sub mixed).add (x.mul x)) rfl,
    Expr.certify env (sum 1 (y.add x) ((k 5).mul y)) (((k 6).mul y).add x) rfl,
    Expr.certify env (sum 2 (y.add x) ((k 5).mul y)) (((square 26).add mixed).add (x.mul x)) rfl⟩

/-- The first four power sums of all four roots are `10`, `36+2h^2`, `154+6h^2` and
`708+12h^2+2h^4`, so they contain no term of first order. For `h = m/n` the power sum of order `k`
is multiplied by `n^k`. -/
theorem joint_powerSums (m n : Int) :
    let l := (first m n).append (second m n)
    let s := m.mul m
    let t := n.mul n
    And (Eq (powerSum 1 l) ((Int.ofNat 10).mul n))
      (And (Eq (powerSum 2 l) (((Int.ofNat 36).mul t).add ((Int.ofNat 2).mul s)))
        (And (Eq (powerSum 3 l) (n.mul (((Int.ofNat 154).mul t).add ((Int.ofNat 6).mul s))))
          (Eq (powerSum 4 l) ((((Int.ofNat 708).mul (t.mul t)).add ((Int.ofNat 12).mul
            (s.mul t))).add
            ((Int.ofNat 2).mul (s.mul s)))))) :=
  let x : Expr := .var 0
  let y : Expr := .var 1
  let env := values (.cons m (.cons n .nil))
  let k := fun n : Nat => Expr.const (.ofNat n)
  let s := x.mul x
  let t := y.mul y
  let sum := fun j : Nat => (pow j (y.sub x)).add ((pow j ((k 3).mul y)).add
    ((pow j (y.add x)).add ((pow j ((k 5).mul y)).add (.const Int.zero))))
  ⟨Expr.certify env (sum 1) ((k 10).mul y) rfl,
    Expr.certify env (sum 2) (((k 36).mul t).add ((k 2).mul s)) rfl,
    Expr.certify env (sum 3) (y.mul (((k 154).mul t).add ((k 6).mul s))) rfl,
    Expr.certify env (sum 4) ((((k 708).mul (t.mul t)).add ((k 12).mul (s.mul t))).add
      ((k 2).mul (s.mul s))) rfl⟩

private theorem split_eq (c : Nat) (m n : Int) :
    Eq ((((Int.ofNat c).mul m)).add (n.sub ((Int.ofNat c).mul m))) n :=
  Expr.certify (values (.cons ((Int.ofNat c).mul m) (.cons n .nil)))
    ((Expr.var 0).add ((Expr.var 1).sub (.var 0))) (.var 1) rfl

/-- For `0 ≤ h ≤ 1/4` the product of the root differences has absolute value at least `119h/4`. With
`h = m/n` this is `119 m n^2 ≤ 16 m (4n+m)(2n-m)`. -/
theorem crossProduct_lower (m n : Int) (hm : Int.NonNeg m) (small : ((Int.ofNat 4).mul m).le n) :
    ((Int.ofNat 119).mul (m.mul (n.mul n))).le (((Int.ofNat 16).mul m).mul
      ((((Int.ofNat 4).mul n).add m).mul (((Int.ofNat 2).mul n).sub m))) :=
  let env := values (.cons m (.cons (n.sub ((Int.ofNat 4).mul m)) .nil))
  have vars : ∀ i, Int.NonNeg (env i) := values_nonneg _ ⟨hm, small, True.intro⟩
  Eq.subst (motive := fun n : Int => ((Int.ofNat 119).mul (m.mul (n.mul n))).le
      (((Int.ofNat 16).mul m).mul ((((Int.ofNat 4).mul n).add m).mul
        (((Int.ofNat 2).mul n).sub m)))) (split_eq 4 m n)
    (let m : Expr := .var 0
    let s : Expr := .var 1
    let k := fun n : Nat => Expr.const (.ofNat n)
    let n := ((k 4).mul m).add s
    nonneg_by env vars ((((k 16).mul m).mul ((((k 4).mul n).add m).mul (((k 2).mul n).sub m))).sub
        ((k 119).mul (m.mul (n.mul n))))
      (m.mul ((s.mul (s.mul (.const (.ofNat 9)))).add (m.mul (s.mul (.const
        (.ofNat 40)))))) rfl rfl)

/-- The product of all four linear factors at `a/2`, multiplied by `16 n^2`, for `h = m/n`. -/
def guard (m n a : Int) : Int :=
  ((((a.sub (.ofNat 2)).mul (a.sub (.ofNat 2))).mul (n.mul n)).sub
    ((Int.ofNat 4).mul (m.mul m))).mul ((a.sub (.ofNat 6)).mul (a.sub (.ofNat 10)))

/-- For `0 ≤ h ≤ 1/4` the product `((x-1)^2-h^2)(x-3)(x-5)` has the signs `+, -, +, +, -, -, +` at
the points `1/2, 1, 3/2, 5/2, 7/2, 9/2, 11/2`. At `1` its value is `-8h^2`. At the other points its
absolute value is at least `135/64`, `63/64`, `175/64`, `297/64`, `585/64` and `1615/64`, and at
least `8h^2`. -/
theorem guard_signs (m n : Int) (hm : Int.NonNeg m) (small : ((Int.ofNat 4).mul m).le n) :
    (And (And (((Int.ofNat 135).mul (n.mul n)).le ((Int.ofNat 4).mul (guard m n (.ofNat 1))))
      (((Int.ofNat 128).mul (m.mul m)).le (guard m n (.ofNat 1)))) (And (And (((Int.ofNat 63).mul
      (n.mul n)).le ((Int.ofNat 4).mul (guard m n (.ofNat 3)))) (((Int.ofNat 128).mul (m.mul
      m)).le (guard m n (.ofNat 3)))) (And (And (((Int.ofNat 175).mul (n.mul n)).le ((Int.ofNat
      4).mul (guard m n (.ofNat 5)))) (((Int.ofNat 128).mul (m.mul m)).le (guard m n (.ofNat
      5)))) (And (And (((Int.ofNat 297).mul (n.mul n)).le ((Int.ofNat 4).mul (guard m n (.ofNat
      7)).neg)) (((Int.ofNat 128).mul (m.mul m)).le (guard m n (.ofNat 7)).neg)) (And (And
      (((Int.ofNat 585).mul (n.mul n)).le ((Int.ofNat 4).mul (guard m n (.ofNat 9)).neg))
      (((Int.ofNat 128).mul (m.mul m)).le (guard m n (.ofNat 9)).neg)) (And (And (((Int.ofNat
      1615).mul (n.mul n)).le ((Int.ofNat 4).mul (guard m n (.ofNat 11)))) (((Int.ofNat 128).mul
      (m.mul m)).le (guard m n (.ofNat 11)))) (Eq (guard m n (.ofNat 2)) ((Int.ofNat 128).mul
      (m.mul m)).neg))))))) :=
  let env := values (.cons m (.cons (n.sub ((Int.ofNat 4).mul m)) .nil))
  have vars : ∀ i, Int.NonNeg (env i) := values_nonneg _ ⟨hm, small, True.intro⟩
  Eq.subst (motive := fun n : Int =>
    (And (And (((Int.ofNat 135).mul (n.mul n)).le ((Int.ofNat 4).mul (guard m n (.ofNat 1))))
      (((Int.ofNat 128).mul (m.mul m)).le (guard m n (.ofNat 1)))) (And (And (((Int.ofNat 63).mul
      (n.mul n)).le ((Int.ofNat 4).mul (guard m n (.ofNat 3)))) (((Int.ofNat 128).mul (m.mul
      m)).le (guard m n (.ofNat 3)))) (And (And (((Int.ofNat 175).mul (n.mul n)).le ((Int.ofNat
      4).mul (guard m n (.ofNat 5)))) (((Int.ofNat 128).mul (m.mul m)).le (guard m n (.ofNat
      5)))) (And (And (((Int.ofNat 297).mul (n.mul n)).le ((Int.ofNat 4).mul (guard m n (.ofNat
      7)).neg)) (((Int.ofNat 128).mul (m.mul m)).le (guard m n (.ofNat 7)).neg)) (And (And
      (((Int.ofNat 585).mul (n.mul n)).le ((Int.ofNat 4).mul (guard m n (.ofNat 9)).neg))
      (((Int.ofNat 128).mul (m.mul m)).le (guard m n (.ofNat 9)).neg)) (And (And (((Int.ofNat
      1615).mul (n.mul n)).le ((Int.ofNat 4).mul (guard m n (.ofNat 11)))) (((Int.ofNat 128).mul
      (m.mul m)).le (guard m n (.ofNat 11)))) (Eq (guard m n (.ofNat 2)) ((Int.ofNat 128).mul
      (m.mul m)).neg)))))))) (split_eq 4 m n)
    (let m : Expr := .var 0
    let s : Expr := .var 1
    let k := fun n : Nat => Expr.const (.ofNat n)
    let n' := ((k 4).mul m).add s
    let guard' := fun a : Expr => ((((a.sub (k 2)).mul (a.sub (k 2))).mul (n'.mul n')).sub
      ((k 4).mul (m.mul m))).mul ((a.sub (k 6)).mul (a.sub (k 10)))
    ⟨⟨nonneg_by env vars (((k 4).mul (guard' (.const (.ofNat 1)))).sub ((k 135).mul (n'.mul
        n'))) ((s.mul (s.mul (.const (.ofNat 45)))).add (m.mul (s.mul (.const (.ofNat 360)))))
        rfl rfl, nonneg_by env vars ((guard' (.const (.ofNat 1))).sub ((k 128).mul (m.mul m)))
        ((s.mul (s.mul (.const (.ofNat 45)))).add (m.mul ((s.mul (.const (.ofNat 360))).add
        (m.mul (.const (.ofNat 412)))))) rfl rfl⟩,
      ⟨nonneg_by env vars (((k 4).mul (guard' (.const (.ofNat 3)))).sub ((k 63).mul (n'.mul n')))
        ((s.mul (s.mul (.const (.ofNat 21)))).add (m.mul (s.mul (.const (.ofNat 168))))) rfl rfl,
        nonneg_by env vars ((guard' (.const (.ofNat 3))).sub ((k 128).mul (m.mul m))) ((s.mul
        (s.mul (.const (.ofNat 21)))).add (m.mul ((s.mul (.const (.ofNat 168))).add (m.mul
        (.const (.ofNat 124)))))) rfl rfl⟩,
      ⟨nonneg_by env vars (((k 4).mul (guard' (.const (.ofNat 5)))).sub ((k 175).mul (n'.mul
        n'))) ((s.mul (s.mul (.const (.ofNat 5)))).add (m.mul (s.mul (.const (.ofNat 40))))) rfl
        rfl, nonneg_by env vars ((guard' (.const (.ofNat 5))).sub ((k 128).mul (m.mul m)))
        ((s.mul (s.mul (.const (.ofNat 45)))).add (m.mul ((s.mul (.const (.ofNat 360))).add
        (m.mul (.const (.ofNat 572)))))) rfl rfl⟩,
      ⟨nonneg_by env vars (((k 4).mul (guard' (.const (.ofNat 7))).neg).sub ((k 297).mul (n'.mul
        n'))) ((s.mul (s.mul (.const (.ofNat 3)))).add (m.mul (s.mul (.const (.ofNat 24))))) rfl
        rfl, nonneg_by env vars ((guard' (.const (.ofNat 7))).neg.sub ((k 128).mul (m.mul m)))
        ((s.mul (s.mul (.const (.ofNat 75)))).add (m.mul ((s.mul (.const (.ofNat 600))).add
        (m.mul (.const (.ofNat 1060)))))) rfl rfl⟩,
      ⟨nonneg_by env vars (((k 4).mul (guard' (.const (.ofNat 9))).neg).sub ((k 585).mul (n'.mul
        n'))) ((s.mul (s.mul (.const (.ofNat 3)))).add (m.mul (s.mul (.const (.ofNat 24))))) rfl
        rfl, nonneg_by env vars ((guard' (.const (.ofNat 9))).neg.sub ((k 128).mul (m.mul m)))
        ((s.mul (s.mul (.const (.ofNat 147)))).add (m.mul ((s.mul (.const (.ofNat 1176))).add
        (m.mul (.const (.ofNat 2212)))))) rfl rfl⟩,
      ⟨nonneg_by env vars (((k 4).mul (guard' (.const (.ofNat 11)))).sub ((k 1615).mul (n'.mul
        n'))) ((s.mul (s.mul (.const (.ofNat 5)))).add (m.mul (s.mul (.const (.ofNat 40))))) rfl
        rfl, nonneg_by env vars ((guard' (.const (.ofNat 11))).sub ((k 128).mul (m.mul m)))
        ((s.mul (s.mul (.const (.ofNat 405)))).add (m.mul ((s.mul (.const (.ofNat 3240))).add
        (m.mul (.const (.ofNat 6332)))))) rfl rfl⟩,
      Expr.certify env (guard' (k 2)) ((k 128).mul (m.mul m)).neg rfl⟩)

/-- For `0 ≤ e ≤ 1/16` the difference `(15+8e)^2 (9+6e)^2 - 15^2 9^2` is at most `50000e`. With
`e = m/n` both sides are multiplied by `n^4`. -/
theorem envelope_le (m n : Int) (hm : Int.NonNeg m) (small : ((Int.ofNat 16).mul m).le n) :
    let p := ((Int.ofNat 15).mul n).add ((Int.ofNat 8).mul m)
    let q := ((Int.ofNat 9).mul n).add ((Int.ofNat 6).mul m)
    let s := n.mul n
    (((p.mul q).mul (p.mul q)).sub ((Int.ofNat 18225).mul (s.mul s))).le
      ((Int.ofNat 50000).mul (m.mul (n.mul s))) :=
  let env := values (.cons m (.cons (n.sub ((Int.ofNat 16).mul m)) .nil))
  have vars : ∀ i, Int.NonNeg (env i) := values_nonneg _ ⟨hm, small, True.intro⟩
  Eq.subst (motive := fun n : Int =>
      let p := ((Int.ofNat 15).mul n).add ((Int.ofNat 8).mul m)
      let q := ((Int.ofNat 9).mul n).add ((Int.ofNat 6).mul m)
      let s := n.mul n
      (((p.mul q).mul (p.mul q)).sub ((Int.ofNat 18225).mul (s.mul s))).le
        ((Int.ofNat 50000).mul (m.mul (n.mul s)))) (split_eq 16 m n)
    (let m : Expr := .var 0
    let s : Expr := .var 1
    let k := fun n : Nat => Expr.const (.ofNat n)
    let n := ((k 16).mul m).add s
    let p := ((k 15).mul n).add ((k 8).mul m)
    let q := ((k 9).mul n).add ((k 6).mul m)
    let t := n.mul n
    nonneg_by env vars (((k 50000).mul (m.mul (n.mul t))).sub
        (((p.mul q).mul (p.mul q)).sub ((k 18225).mul (t.mul t))))
      (m.mul ((s.mul (s.mul (s.mul (.const (.ofNat 6260))))).add (m.mul ((s.mul (s.mul (.const
        (.ofNat 261276)))).add (m.mul ((s.mul (.const (.ofNat 3537600))).add (m.mul (.const
        (.ofNat 15353600))))))))) rfl rfl)

end Omega.SplitPair

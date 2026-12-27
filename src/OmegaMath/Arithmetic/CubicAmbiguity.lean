/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.NonnegativityCertificate

/-!
Omega original.

Two placements of five points on a line with equal squared distances along two triangles that share
a point. One placement is simple and the other has a repeated point, and the two cyclic products
of the second triangle differ by an amount of third order in the spacing.
-/

noncomputable section

@[expose] public section

namespace Omega.CubicAmbiguity

open Geometry.BargmannGram.Polynomial (Expr)
open NonnegativityCertificate

/-- The five coefficients `0, 1, 2, 3, -1`. -/
def simple (i : Nat) : Int :=
  values (.cons (.ofNat 0) (.cons (.ofNat 1) (.cons (.ofNat 2) (.cons (.ofNat 3)
    (.cons (.negSucc 0) .nil))))) i

/-- The five coefficients `0, 1, 2, -3, 1`, in which the coefficient `1` occurs twice. -/
def repeated (i : Nat) : Int :=
  values (.cons (.ofNat 0) (.cons (.ofNat 1) (.cons (.ofNat 2) (.cons (.negSucc 2)
    (.cons (.ofNat 1) .nil))))) i

/-- The squared distance of two of the points with spacing `d`. -/
def distance (s : Nat → Int) (d : Int) (i j : Nat) : Int :=
  ((d.mul (s i)).sub (d.mul (s j))).mul ((d.mul (s i)).sub (d.mul (s j)))

/-- The two placements have equal squared distances on the six edges of the triangles `0, 1, 2` and
`0, 3, 4`. -/
theorem distances_agree (d : Int) :
    And (Eq (distance simple d 0 1) (distance repeated d 0 1))
      (And (Eq (distance simple d 1 2) (distance repeated d 1 2))
        (And (Eq (distance simple d 0 2) (distance repeated d 0 2))
          (And (Eq (distance simple d 0 3) (distance repeated d 0 3))
            (And (Eq (distance simple d 3 4) (distance repeated d 3 4))
              (Eq (distance simple d 0 4) (distance repeated d 0 4)))))) :=
  let env := values (.cons d .nil)
  let e := fun (s : Nat → Int) (i j : Nat) =>
    let u := ((Expr.var 0).mul (.const (s i))).sub ((Expr.var 0).mul (.const (s j)))
    u.mul u
  ⟨rfl, rfl, rfl, Expr.certify env (e simple 0 3) (e repeated 0 3) rfl,
    Expr.certify env (e simple 3 4) (e repeated 3 4) rfl,
    Expr.certify env (e simple 0 4) (e repeated 0 4) rfl⟩

/-- The second placement repeats a point. In the first placement the coefficients are the five
different numbers `3, 2, 1, 0, -1`, in this order at the positions `3, 2, 1, 0, 4`. -/
theorem repeated_and_simple :
    And (Eq (repeated 1) (repeated 4)) (And (Eq (simple 3) (.ofNat 3))
      (And (Eq (simple 2) (.ofNat 2)) (And (Eq (simple 1) (.ofNat 1))
        (And (Eq (simple 0) (.ofNat 0)) (Eq (simple 4) (.negSucc 0)))))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The real part of `(a + i x)(a + i y)(a + i z)`. -/
def realPart (a x y z : Int) : Int :=
  ((a.mul a).mul a).sub (a.mul ((x.mul y).add ((y.mul z).add (z.mul x))))

/-- The imaginary part of `(a + i x)(a + i y)(a + i z)`. -/
def imaginaryPart (a x y z : Int) : Int :=
  ((a.mul a).mul (x.add (y.add z))).sub ((x.mul y).mul z)

/-- Three differences around a triangle add to zero, and the imaginary part of the product of the
three factors `a + i x` is then minus the product of the differences. -/
theorem imaginaryPart_of_sum_zero (a x y z : Int) (h : Eq (x.add (y.add z)) Int.zero) :
    Eq (imaginaryPart a x y z) ((x.mul y).mul z).neg :=
  (congrArg (fun t : Int => ((a.mul a).mul t).sub ((x.mul y).mul z)) h).trans
    ((congrArg (fun t : Int => t.sub ((x.mul y).mul z)) (Int.mul_zero (a.mul a))).trans
      (Int.zero_add _))

/-- The squared modulus of the product is the product of the three squared moduli. -/
theorem modulus (a x y z : Int) :
    Eq (((realPart a x y z).mul (realPart a x y z)).add
        ((imaginaryPart a x y z).mul (imaginaryPart a x y z)))
      ((((a.mul a).add (x.mul x)).mul ((a.mul a).add (y.mul y))).mul ((a.mul a).add (z.mul z))) :=
  let a' : Expr := .var 0
  let x' : Expr := .var 1
  let y' : Expr := .var 2
  let z' : Expr := .var 3
  let re := ((a'.mul a').mul a').sub (a'.mul ((x'.mul y').add ((y'.mul z').add (z'.mul x'))))
  let im := ((a'.mul a').mul (x'.add (y'.add z'))).sub ((x'.mul y').mul z')
  let q := fun t : Expr => (a'.mul a').add (t.mul t)
  Expr.certify (values (.cons a (.cons x (.cons y (.cons z .nil)))))
    ((re.mul re).add (im.mul im)) (((q x').mul (q y')).mul (q z')) rfl

/-- On the triangle `0, 3, 4` the two placements give the imaginary parts `-12 d^3` and `12 d^3`
and equal real parts. -/
theorem second_triangle (a d : Int) :
    let part := fun (f : Int → Int → Int → Int → Int) (s : Nat → Int) =>
      f a (d.mul ((s 0).sub (s 3))) (d.mul ((s 3).sub (s 4))) (d.mul ((s 4).sub (s 0)))
    And (Eq (part imaginaryPart simple) ((Int.negSucc 11).mul ((d.mul d).mul d)))
      (And (Eq (part imaginaryPart repeated) ((Int.ofNat 12).mul ((d.mul d).mul d)))
        (Eq (part realPart simple) (part realPart repeated))) :=
  let env := values (.cons a (.cons d .nil))
  let a' : Expr := .var 0
  let d' : Expr := .var 1
  let u := fun (s : Nat → Int) (i j : Nat) => d'.mul (.const ((s i).sub (s j)))
  let im := fun s : Nat → Int => ((a'.mul a').mul ((u s 0 3).add ((u s 3 4).add (u s 4 0)))).sub
    (((u s 0 3).mul (u s 3 4)).mul (u s 4 0))
  let re := fun s : Nat → Int => ((a'.mul a').mul a').sub (a'.mul (((u s 0 3).mul (u s 3 4)).add
    (((u s 3 4).mul (u s 4 0)).add ((u s 4 0).mul (u s 0 3)))))
  ⟨Expr.certify env (im simple) ((Expr.const (.negSucc 11)).mul ((d'.mul d').mul d')) rfl,
    Expr.certify env (im repeated) ((Expr.const (.ofNat 12)).mul ((d'.mul d').mul d')) rfl,
    Expr.certify env (re simple) (re repeated) rfl⟩

/-- The product of the three squared moduli on the triangle `0, 3, 4`. -/
def denominator (a d : Int) : Int :=
  (((a.mul a).add ((Int.ofNat 9).mul (d.mul d))).mul
    ((a.mul a).add ((Int.ofNat 16).mul (d.mul d)))).mul ((a.mul a).add (d.mul d))

/-- For `0 ≤ 4d ≤ a` the denominator lies between `a^6` and `425/128` times `a^6`. So the imaginary
parts have absolute value between `(1536/425) (d/a)^3` and `12 (d/a)^3` after division. -/
theorem denominator_bounds (a d : Int) (hd : Int.NonNeg d) (small : ((Int.ofNat 4).mul d).le a) :
    let cube := (a.mul a).mul a
    And ((cube.mul cube).le (denominator a d))
      (((Int.ofNat 128).mul (denominator a d)).le ((Int.ofNat 425).mul (cube.mul cube))) :=
  let rest := a.sub ((Int.ofNat 4).mul d)
  let env := values (.cons d (.cons rest .nil))
  let d : Expr := .var 0
  let s : Expr := .var 1
  let a' := ((Expr.const (.ofNat 4)).mul d).add s
  let sq := a'.mul a'
  let cube := sq.mul a'
  let den := ((sq.add ((Expr.const (.ofNat 9)).mul (d.mul d))).mul
    (sq.add ((Expr.const (.ofNat 16)).mul (d.mul d)))).mul (sq.add (d.mul d))
  have vars : ∀ i, Int.NonNeg (env i) := values_nonneg _ ⟨hd, small, True.intro⟩
  have value : Eq (a'.eval env) a := Expr.certify (values (.cons a (.cons (d.eval env) .nil)))
    (((Expr.const (.ofNat 4)).mul (.var 1)).add ((Expr.var 0).sub
      ((Expr.const (.ofNat 4)).mul (.var 1)))) (.var 0) rfl
  Eq.subst (motive := fun a : Int =>
      let cube := (a.mul a).mul a
      And ((cube.mul cube).le (denominator a (d.eval env)))
        (((Int.ofNat 128).mul (denominator a (d.eval env))).le
          ((Int.ofNat 425).mul (cube.mul cube)))) value
    ⟨nonneg_by env vars (den.sub (cube.mul cube))
      (d.mul (d.mul ((s.mul (s.mul (s.mul (s.mul (.const (.ofNat 26)))))).add (d.mul ((s.mul
        (s.mul (s.mul (.const (.ofNat 416))))).add (d.mul ((s.mul (s.mul (.const (.ofNat
        2665)))).add (d.mul ((s.mul (.const (.ofNat 8008))).add (d.mul (.const (.ofNat
        9504)))))))))))) rfl rfl,
      nonneg_by env vars (((Expr.const (.ofNat 425)).mul (cube.mul cube)).sub
          ((Expr.const (.ofNat 128)).mul den))
      ((s.mul (s.mul (s.mul (s.mul (s.mul (s.mul (.const (.ofNat 297)))))))).add (d.mul ((s.mul
        (s.mul (s.mul (s.mul (s.mul (.const (.ofNat 7128))))))).add (d.mul ((s.mul (s.mul (s.mul
        (s.mul (.const (.ofNat 67952)))))).add (d.mul ((s.mul (s.mul (s.mul (.const (.ofNat
        326912))))).add (d.mul ((s.mul (s.mul (.const (.ofNat 799360)))).add (d.mul (s.mul
        (.const (.ofNat 799744))))))))))))) rfl rfl⟩

/-- If a coordinate error is at most `10000 e/d^2` and `e` is at most `d^3/10^6`, then four such
errors leave at least `24/25` of the spacing `d`, stated after multiplication by `25 d^2`. -/
theorem spacing_left (d e : Int) (small : ((Int.ofNat 1000000).mul e).le ((d.mul d).mul d)) :
    ((Int.ofNat 24).mul ((d.mul d).mul d)).le
      ((Int.ofNat 25).mul (((d.mul d).mul d).sub ((Int.ofNat 40000).mul e))) :=
  let d' : Expr := .var 0
  let e' : Expr := .var 1
  let cube := (d'.mul d').mul d'
  let k := fun n : Nat => Expr.const (.ofNat n)
  nonneg (values (.cons d (.cons e .nil)))
    (((k 25).mul (cube.sub ((k 40000).mul e'))).sub ((k 24).mul cube))
    (.close 0 0 (.cons 1 .nil)) (.cons (cube.sub ((k 1000000).mul e')) .nil) rfl
    ⟨small, True.intro⟩

end Omega.CubicAmbiguity

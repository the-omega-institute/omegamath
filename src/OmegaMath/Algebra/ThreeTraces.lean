/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

Recovery of the two one-dimensional values and of the square difference of the two remaining
values from three traces in the regular representation of the group of permutations of three
letters. Only the ring identities are stated.
-/

noncomputable section

@[expose] public section

namespace Omega.ThreeTraces

open Polynomial (Expr Variables)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The trace at the identity. -/
def atOne (a b w : A) : A := r.add (r.add a b) (r.add w w)

/-- The trace at a transposition. -/
def atSwap (a b : A) : A := r.sub a b

/-- The trace at a three-cycle. -/
def atCycle (a b w : A) : A := r.sub (r.add a b) w

/-- The integer multiples three, six and nine of a ring element. -/
def thrice (x : A) : A := r.add x (r.add x x)

/-- The three traces determine three times the moment of the two-dimensional block, and six times
each of the two one-dimensional moments. -/
theorem recover (law : r.Laws) (a b w : A) :
    let e := atOne r a b w
    let f := atSwap r a b
    let c := atCycle r a b w
    And (r.eqv (r.sub e c) (thrice r w))
      (And (r.eqv (r.add (r.add e (r.add c c)) (thrice r f)) (thrice r (r.add a a)))
        (r.eqv (r.sub (r.add e (r.add c c)) (thrice r f)) (thrice r (r.add b b)))) :=
  let a' : Expr := .var 0
  let b' : Expr := .var 1
  let w' : Expr := .var 2
  let e := (a'.add b').add (w'.add w')
  let f := a'.sub b'
  let c := (a'.add b').sub w'
  let t := fun x : Expr => x.add (x.add x)
  let vars : Variables A := .cons a (.cons b (.cons w (.nil r)))
  ⟨Polynomial.prove r law vars (e.sub c) (t w') rfl,
    Polynomial.prove r law vars ((e.add (c.add c)).add (t f)) (t (a'.add a')) rfl,
    Polynomial.prove r law vars ((e.add (c.add c)).sub (t f)) (t (b'.add b')) rfl⟩

/-- With block values `s` and `t`, six times the difference of the two second traces minus the
square of the difference of the two first traces is nine times `(s - t)^2`. The identity does not
involve the one-dimensional values. -/
theorem discriminant (law : r.Laws) (a b s t : A) :
    let first := r.sub (atOne r a b (r.add s t)) (atCycle r a b (r.add s t))
    let w := r.add (r.square s) (r.square t)
    let second := r.sub (atOne r (r.square a) (r.square b) w)
      (atCycle r (r.square a) (r.square b) w)
    r.eqv (r.sub (thrice r (r.add second second)) (r.square first))
      (thrice r (thrice r (r.square (r.sub s t)))) :=
  let a' : Expr := .var 0
  let b' : Expr := .var 1
  let s' : Expr := .var 2
  let t' : Expr := .var 3
  let u := fun x : Expr => x.add (x.add x)
  let diff := fun a b w : Expr => ((a.add b).add (w.add w)).sub ((a.add b).sub w)
  let first := diff a' b' (s'.add t')
  let second := diff a'.square b'.square (s'.square.add t'.square)
  Polynomial.prove r law (.cons a (.cons b (.cons s (.cons t (.nil r)))))
    ((u (second.add second)).sub first.square) (u (u (s'.sub t').square)) rfl

/-- The criterion takes the value `36` on the traces with one-dimensional values `0`, `0` and block
values `0`, `2`, and the value `0` on those with one-dimensional values `2`, `2` and block values
`0`, `0`. In both cases the two traces at the identity are `4` and `8`. -/
theorem criterion_values :
    let value := fun a b s t : Int =>
      (thrice intRing ((((a.mul a).add (b.mul b)).add (((s.mul s).add (t.mul t)).add
        ((s.mul s).add (t.mul t)))).sub (((a.mul a).add (b.mul b)).sub
          ((s.mul s).add (t.mul t))) |>.mul (.ofNat 2))).sub
        (intRing.square ((atOne intRing a b (s.add t)).sub (atCycle intRing a b (s.add t))))
    And (Eq (value (.ofNat 0) (.ofNat 0) (.ofNat 0) (.ofNat 2)) (.ofNat 36))
      (And (Eq (value (.ofNat 2) (.ofNat 2) (.ofNat 0) (.ofNat 0)) (.ofNat 0))
        (And (Eq (atOne intRing (.ofNat 0) (.ofNat 0) (.ofNat 2)) (.ofNat 4))
          (And (Eq (atOne intRing (.ofNat 2) (.ofNat 2) (.ofNat 0)) (.ofNat 4))
            (And (Eq (atOne intRing (.ofNat 0) (.ofNat 0) (.ofNat 4)) (.ofNat 8))
              (Eq (atOne intRing (.ofNat 4) (.ofNat 4) (.ofNat 0)) (.ofNat 8)))))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Omega.ThreeTraces

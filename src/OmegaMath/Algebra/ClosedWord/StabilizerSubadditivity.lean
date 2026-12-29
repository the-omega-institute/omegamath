/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.TetrahedralFrame

/-!
Omega original.

Trace pairing of the tetrahedral frame and finite robustness certificates in
signed Pauli weight coordinates. The constant coordinate is one. Twirling
retains one coordinate per weight. The census uses local Pauli frames and
signs, with multiplicity for choices giving the same profile. Costs and
target moments are computed in the quadratic integers with denominator four.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.StabilizerSubadditivity

open TetrahedralFrame

/-- Sum of the four frame characters at a Pauli label. -/
theorem frame (u : F4) :
    Eq ((((chi .zero u).add (chi .one u)).add (chi .two u)).add (chi .three u))
      (Bool.rec (motive := fun _ => Int) Int.zero (.ofNat 4) (u.beq .zero)) :=
  F4.rec rfl rfl rfl rfl u

/-- Twice the trace pairing times Q, where the squared radius is P/Q. -/
def overlap (P Q : Int) (x y : F4) : Int :=
  let k := fun u => (chi x u).mul (chi y u)
  Q.add ((((k .one).add (k .two)).add (k .three)).mul P)

/-- The diagonal coefficient is three and the off-diagonal coefficient is −1. -/
theorem traceFormula (P Q : Int) (x y : F4) :
    Eq (overlap P Q x y)
      (Bool.rec (motive := fun _ => Int) (Q.add (Int.one.neg.mul P))
        (Q.add ((Int.ofNat 3).mul P)) (x.beq y)) :=
  F4.rec (F4.rec rfl rfl rfl rfl y) (F4.rec rfl rfl rfl rfl y)
    (F4.rec rfl rfl rfl rfl y) (F4.rec rfl rfl rfl rfl y) x

/-- Specialization to rational radius p/q. -/
theorem rational (p q : Int) (x y : F4) :
    Eq (overlap (p.mul p) (q.mul q) x y)
      (Bool.rec (motive := fun _ => Int) ((q.mul q).add (Int.one.neg.mul (p.mul p)))
        ((q.mul q).add ((Int.ofNat 3).mul (p.mul p))) (x.beq y)) :=
  traceFormula _ _ _ _

/-- Single-site Hamming distance. -/
def mismatch (x y : F4) : Nat := Bool.rec 1 0 (x.beq y)

/-- Three-site Hamming distance. -/
def distance (x y : Point) : Nat :=
  ((mismatch x.first y.first).add (mismatch x.second y.second)).add (mismatch x.third y.third)

/-- At squared radius 1/3 the tensor fidelity is three to the negative distance. -/
theorem fidelity (x y : Point) :
    let f := overlap Int.one (Int.ofNat 3)
    Eq ((((f x.first y.first).mul (f x.second y.second)).mul (f x.third y.third)).mul
      (Int.ofNat (Nat.pow 3 (distance x y)))) (Int.ofNat 216) :=
  let v := Bool.rec (motive := fun _ => Int) (Int.ofNat 2) (Int.ofNat 6)
  let w := Bool.rec (motive := fun _ => Nat) 1 0
  have step (a b c : Bool) :
      Eq ((((v a).mul (v b)).mul (v c)).mul
        (Int.ofNat (Nat.pow 3 (((w a).add (w b)).add (w c))))) (Int.ofNat 216) :=
    Bool.rec (Bool.rec (Bool.rec rfl rfl c) (Bool.rec rfl rfl c) b)
      (Bool.rec (Bool.rec rfl rfl c) (Bool.rec rfl rfl c) b) a
  let h := traceFormula Int.one (Int.ofNat 3)
  (Eq.map₂ Int.mul (Eq.map₂ Int.mul (Eq.map₂ Int.mul (h x.first y.first) (h x.second y.second))
    (h x.third y.third)) (Eq.refl (Int.ofNat (Nat.pow 3 (distance x y))))).trans
      (step (x.first.beq y.first) (x.second.beq y.second) (x.third.beq y.third))

/-- Signed Pauli sums of weights one, two and three. -/
abbrev Profile := Prod Int (Prod Int Int)

/-- Sign of a binary label. -/
def s (a : Bool) : Int := Bool.rec Int.one Int.one.neg a

/-- Two independent signed axes. -/
def productPair (a b : Bool) : Profile := ⟨(s a).add (s b), (s a).mul (s b), Int.zero⟩

/-- Three signed correlations in a Bell frame. -/
def bell (a b c : Bool) : Profile := ⟨Int.zero, ((s a).add (s b)).add (s c), Int.zero⟩

/-- Tensor with a signed Pauli eigenstate. -/
def extend (p : Profile) (d : Bool) : Profile :=
  ⟨p.fst.add (s d), p.snd.fst.add (p.fst.mul (s d)), p.snd.fst.mul (s d)⟩

/-- GHZ frame with two signed pair generators and a transverse triple.
Each pair contributes a minus sign when multiplied by the triple. -/
def ghz (a b c : Bool) : Profile :=
  let pairs := ((s a).add (s b)).add ((s a).mul (s b))
  ⟨Int.zero, pairs, (s c).mul (Int.one.sub pairs)⟩

/-- Two-site dual functional scaled by four. -/
def dual2 (p : Profile) : Int := (Int.one.neg.add (Int.two.mul p.fst)).add p.snd.fst

/-- Three-site dual functional scaled by twelve. -/
def dual3 (p : Profile) : Int :=
  (((Int.negSucc 2).add ((Int.ofNat 3).mul p.fst)).add p.snd.fst).add
    ((Int.ofNat 3).mul p.snd.snd)

/-- Sum over both signs. -/
def both (f : Bool → Nat) := (f .false).add (f .true)

private def every (f : Bool → Bool) := Bool.and (f .false) (f .true)

private theorem each (f : Bool → Bool) (h : Eq (every f) .true) (a : Bool) :
    Eq (f a) .true :=
  Bool.rec (Bool.and_eq_true_iff.mp h).left (Bool.and_eq_true_iff.mp h).right a

/-- Dual feasibility on product states. -/
theorem productBound (a b : Bool) : Nat.le (dual2 (productPair a b)).natAbs 4 :=
  let f := fun x y => Nat.ble (dual2 (productPair x y)).natAbs 4
  Nat.le_of_ble_eq_true (each (f a) (each (fun x => every (f x)) rfl a) b)

private theorem three (f : Bool → Bool → Bool → Bool)
    (h : Eq (every (fun x => every (fun y => every (f x y)))) .true) (a b c : Bool) :
    Eq (f a b c) .true :=
  each (f a b) (each (fun y => every (f a y))
    (each (fun x => every (fun y => every (f x y))) h a) b) c

/-- Dual feasibility on both two-site families. -/
theorem bound2 (a b c : Bool) :
    And (Nat.le (dual2 (productPair a b)).natAbs 4)
      (Nat.le (dual2 (bell a b c)).natAbs 4) :=
  ⟨productBound a b, Nat.le_of_ble_eq_true
    (three (fun x y z => Nat.ble (dual2 (bell x y z)).natAbs 4) rfl a b c)⟩

/-- Dual feasibility on products, Bell products and GHZ frames. -/
theorem bound3 (a b c d : Bool) :
    And (Nat.le (dual3 (extend (productPair a b) d)).natAbs 12)
      (And (Nat.le (dual3 (extend (bell a b c) d)).natAbs 12)
        (Nat.le (dual3 (ghz a b c)).natAbs 12)) :=
  let test := fun p => Nat.ble (dual3 p).natAbs 12
  let f := fun x y z w => test (extend (bell x y z) w)
  ⟨Nat.le_of_ble_eq_true (three (fun x y z => test (extend (productPair x y) z)) rfl a b d),
    Nat.le_of_ble_eq_true (each (f a b c)
      (three (fun x y z => every (f x y z)) rfl a b c) d),
    Nat.le_of_ble_eq_true (three (fun x y z => test (ghz x y z)) rfl a b c)⟩

/-- Product axes have nine choices. Each Bell sign word allows three
axis permutations of the prescribed parity. -/
def census2 (f : Profile → Nat) : Nat :=
  both (fun a => both (fun b =>
    (Nat.mul 9 (f (productPair a b))).add (Nat.mul 3 (both (fun c => f (bell a b c))))))

/-- Bell products have three isolated sites, three isolated axes and three
permutations. GHZ frames have 27 axis triples and two transverse parities. -/
def census3 (f : Profile → Nat) : Nat :=
  both (fun a => both (fun b => both (fun c =>
    ((Nat.mul 27 (f (extend (productPair a b) c))).add
      (Nat.mul 27 (both (fun d => f (extend (bell a b c) d))))).add
        (Nat.mul 54 (f (ghz a b c))))))

/-- Population of the two signed frame censuses. -/
theorem totals : And (Eq (census2 (fun _ => 1)) 60) (Eq (census3 (fun _ => 1)) 1080) :=
  ⟨rfl, rfl⟩

/-- Coefficients of 1 and √3. -/
abbrev Quad := Prod Int Int

/-- Addition of quadratic integers. -/
def plus (x y : Quad) : Quad := ⟨x.fst.add y.fst, x.snd.add y.snd⟩

/-- Integer scalar action. -/
def scale (a : Int) (x : Quad) : Quad := ⟨a.mul x.fst, a.mul x.snd⟩

/-- Difference of quadratic integers. -/
def minus (x y : Quad) := plus x (scale Int.one.neg y)

/-- Sign test by comparing squares only when the two terms have opposite signs. -/
def positive (x : Quad) : Bool :=
  let a := x.fst.natAbs
  let b := x.snd.natAbs
  let l := a.mul a
  let r := Nat.mul 3 (b.mul b)
  Int.casesOn x.fst
    (fun _ => Int.casesOn x.snd (fun _ => Nat.ble 1 (a.add b)) (fun _ => Nat.ble r.succ l))
    (fun _ => Int.casesOn x.snd (fun _ => Nat.ble l.succ r) (fun _ => .false))

/-- Absolute value in the positive real embedding. -/
def absolute (x : Quad) : Quad := Bool.rec (scale Int.one.neg x) x (positive x)

/-- A profile and a signed numerator. -/
abbrev Term := Prod Profile Quad

/-- Evaluate a linear functional on a weighted profile. -/
def row (f : Profile → Int) (v : Term) := scale (f v.fst) v.snd

/-- Contribution to the variation norm. -/
def cost (v : Term) := absolute v.snd

/-- Two-site primal decomposition with denominator four. -/
def mix2 (f : Term → Quad) :=
  plus (plus (f ⟨productPair .true .true, .ofNat 3, .negSucc 1⟩)
    (f ⟨bell .true .true .true, .negSucc 1, Int.zero⟩))
    (f ⟨productPair .false .false, .ofNat 3, Int.two⟩)

/-- Three-site primal decomposition with denominator four. -/
def mix3 (f : Term → Quad) :=
  plus (plus (f ⟨extend (productPair .true .true) .true, .ofNat 5, .negSucc 2⟩)
    (f ⟨extend (bell .true .true .true) .false, .negSucc 3, Int.zero⟩))
    (plus (f ⟨extend (bell .false .false .false) .false, .negSucc 4, .ofNat 3⟩)
      (f ⟨extend (productPair .false .false) .false, .ofNat 8, Int.zero⟩))

/-- Mass and both nonconstant target moments. -/
theorem primal2 :
    And (Eq (mix2 (row (fun _ => Int.one))) ⟨.ofNat 4, Int.zero⟩)
      (And (Eq (mix2 (row Prod.fst)) ⟨Int.zero, .ofNat 8⟩)
        (Eq (mix2 (row (fun p => p.snd.fst))) ⟨.ofNat 12, Int.zero⟩)) :=
  ⟨rfl, rfl, rfl⟩

/-- The weight-j target moment is four times binomial(3,j) times √3 to power j. -/
theorem primal3 :
    And (Eq (mix3 (row (fun _ => Int.one))) ⟨.ofNat 4, Int.zero⟩)
      (And (Eq (mix3 (row Prod.fst)) ⟨Int.zero, .ofNat 12⟩)
        (And (Eq (mix3 (row (fun p => p.snd.fst))) ⟨.ofNat 36, Int.zero⟩)
          (Eq (mix3 (row (fun p => p.snd.snd))) ⟨Int.zero, .ofNat 12⟩))) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The dual attains the two-site cost (2 + 4√3)/4. -/
theorem equality2 :
    And (Eq (mix2 cost) ⟨Int.two, .ofNat 4⟩)
      (Eq (mix2 (row dual2)) (scale (.ofNat 4) (mix2 cost))) := ⟨rfl, rfl⟩

/-- The dual attains the three-site cost (2 + 6√3)/4. -/
theorem equality3 :
    And (Eq (mix3 cost) ⟨Int.two, .ofNat 6⟩)
      (Eq (mix3 (row dual3)) (scale (.ofNat 12) (mix3 cost))) := ⟨rfl, rfl⟩

/-- Strict bounds against R₁², R₁³ and R₁ R₂ in that order, with R₁ = √3. -/
theorem strictBounds :
    And (Eq (positive (minus ⟨.ofNat 12, Int.zero⟩ (mix2 cost))) .true)
      (And (Eq (positive (minus ⟨Int.zero, .ofNat 12⟩ (mix3 cost))) .true)
        (Eq (positive (minus ⟨.ofNat 12, Int.two⟩ (mix3 cost))) .true)) :=
  ⟨rfl, rfl, rfl⟩

end Omega.ClosedWord.StabilizerSubadditivity

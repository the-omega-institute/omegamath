/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Combinatorics.CycleDuality

/-!
Omega original.

Ternary binary tensors, their integer Walsh transforms and two changes
of coefficients. The Eisenstein calculation clears the discriminant.
In the four-element field the two cube roots give a diagonal form and a
product rule for vertices of arbitrary degree.
-/

noncomputable section

@[expose] public section

namespace Omega.TernaryTensorBridge

open NotAllEqual

/-- Integer tensor on three binary sites. -/
abbrev Cube := F2 → F2 → F2 → Int

/-- Integer indicator of a bit. -/
def bit (x : F2) : Int := F2.rec Int.zero Int.one x

/-- Not-all-equal tensor. -/
def mixed : Cube := fun a b c => bit (nae ⟨a, b, c⟩)

/-- Even-parity tensor. -/
def parity : Cube := fun a b c => bit (flipBit ((a.add b).add c))

/-- All-equal tensor, also called GHZ. -/
def delta : Cube := fun a b c => bit (flipBit (nae ⟨a, b, c⟩))

/-- Mass at the origin. -/
def origin : Cube := fun a b c =>
  ((bit (flipBit a)).mul (bit (flipBit b))).mul (bit (flipBit c))

/-- Remove the origin from even parity. This is W with both basis labels exchanged. -/
def puncture : Cube := fun a b c => (parity a b c).sub (origin a b c)

/-- The three terms with exactly one zero. -/
theorem wSupport (a b c : F2) :
    Eq (puncture a b c) (((((bit (flipBit a)).mul (bit b)).mul (bit c)).add
      (((bit a).mul (bit (flipBit b))).mul (bit c))).add
        (((bit a).mul (bit b)).mul (bit (flipBit c)))) :=
  F2.rec (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b)
    (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b) a

/-- Sum over a binary index. -/
def pairSum (f : F2 → Int) := (f .zero).add (f .one)

/-- Unnormalized Walsh transform in all legs. -/
def walsh (T : Cube) (i j k : F2) :=
  pairSum fun a => pairSum fun b => pairSum fun c =>
    (CycleDuality.sign (((i.mul a).add (j.mul b)).add (k.mul c))).mul (T a b c)

/-- Parity transforms to equality, while NAE has a negative punctured part. -/
theorem transforms (i j k : F2) :
    And (Eq (walsh parity i j k) ((Int.ofNat 4).mul (delta i j k)))
      (Eq (walsh mixed i j k)
        (((Int.ofNat 6).mul (origin i j k)).sub (Int.two.mul (puncture i j k)))) :=
  F2.rec (F2.rec (F2.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ k) (F2.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ k) j)
    (F2.rec (F2.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ k) (F2.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ k) j) i

/-- Binary slice determinant. -/
def det (f : F2 → F2 → Int) :=
  ((f .zero .zero).mul (f .one .one)).sub ((f .zero .one).mul (f .one .zero))

/-- Cayley hyperdeterminant as the discriminant of the slice pencil. -/
def cayley (T : Cube) :=
  let a := det (T .zero)
  let c := det (T .one)
  let b := ((det (fun i j => (T .zero i j).add (T .one i j))).sub a).sub c
  (b.mul b).sub (((Int.ofNat 4).mul a).mul c)

/-- The four integer hyperdeterminants. -/
theorem discriminants :
    And (Eq (cayley parity) (.ofNat 4)) (And (Eq (cayley puncture) Int.zero)
      (And (Eq (cayley mixed) (.negSucc 2)) (Eq (cayley delta) Int.one))) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Minor of the first flattening with two specified columns. -/
def minor (T : Cube) (a b c d : F2) :=
  ((T .zero a b).mul (T .one c d)).sub ((T .one a b).mul (T .zero c d))

/-- Unit minors certify full row rank. -/
theorem cutMinors :
    And (Eq (minor parity .zero .zero .zero .one) Int.one)
      (And (Eq (minor puncture .one .one .zero .one) Int.one)
        (Eq (minor mixed .zero .one .zero .zero) Int.one)) := ⟨rfl, rfl, rfl⟩

/-- Rotate the three legs to transport the cut certificates. -/
theorem cyclic (a b c : F2) :
    And (Eq (parity a b c) (parity b c a)) (And (Eq (puncture a b c) (puncture b c a))
      (Eq (mixed a b c) (mixed b c a))) :=
  F2.rec
    (F2.rec (F2.rec ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ c)
      (F2.rec ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ c) b)
    (F2.rec (F2.rec ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ c)
      (F2.rec ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ c) b) a

/-- All three nonzero binary slice combinations have odd determinants. -/
theorem nonsplit :
    And (Eq (det (mixed .zero)) (.negSucc 0)) (And (Eq (det (mixed .one)) (.negSucc 0))
      (Eq (det (fun a b => (mixed .zero a b).add (mixed .one a b))) (.negSucc 2))) :=
  ⟨rfl, rfl, rfl⟩

/-- Coefficients of the tensor cube of e₁ + t e₀ in ascending order. -/
def coeffs (a b c : F2) : Prod Int (Prod Int (Prod Int Int)) :=
  let x := bit a
  let y := bit b
  let z := bit c
  let u := bit (flipBit a)
  let v := bit (flipBit b)
  let w := bit (flipBit c)
  ⟨(x.mul y).mul z, (((u.mul y).mul z).add ((x.mul v).mul z)).add ((x.mul y).mul w),
    (((u.mul v).mul z).add ((u.mul y).mul w)).add ((x.mul v).mul w), (u.mul v).mul w⟩

/-- Subtracting the constant cube leaves W as the linear coefficient,
giving a two-cube degeneration without a limiting operation. -/
theorem degeneration (a b c : F2) :
    Eq (coeffs a b c) ⟨((bit a).mul (bit b)).mul (bit c), puncture a b c,
      puncture (flipBit a) (flipBit b) (flipBit c), origin a b c⟩ :=
  F2.rec (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b)
    (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b) a

/-- Coefficients of 1 and ω modulo ω² + ω + 1. -/
abbrev Eisenstein := Prod Int Int

/-- Multiplication in the integral quadratic basis. -/
def times (x y : Eisenstein) : Eisenstein :=
  let t := x.snd.mul y.snd
  ⟨(x.fst.mul y.fst).sub t, ((x.fst.mul y.snd).add (x.snd.mul y.fst)).sub t⟩

/-- Tensor cube of the vector (1,x). -/
def cube (x : Eisenstein) (a b c : F2) :=
  let f := F2.rec (motive := fun _ => Eisenstein) ⟨Int.one, Int.zero⟩ x
  times (times (f a) (f b)) (f c)

/-- The difference of two cubes is NAE times the difference of conjugate roots. -/
theorem splitCharZero (a b c : F2) :
    let u := cube ⟨Int.zero, .negSucc 0⟩ a b c
    let v := cube ⟨Int.one, Int.one⟩ a b c
    Eq (Prod.mk (u.fst.sub v.fst) (u.snd.sub v.snd))
      ⟨(mixed a b c).neg, (Int.negSucc 1).mul (mixed a b c)⟩ :=
  F2.rec (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b)
    (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b) a

/-- The two primitive cube roots over the four-element field. -/
def root (i : F2) : F4 := F2.rec .two .three i

/-- Binary change-of-basis matrix. -/
def entry (x i : F2) : F4 := F2.rec .one (root i) x

/-- Tensor cube of one column. -/
def column (i a b c : F2) := ((entry a i).mul (entry b i)).mul (entry c i)

/-- The alternating pairing of rows is the binary alternating matrix. -/
theorem inverse (x y : F2) :
    Eq (((entry x .zero).mul (entry y .one)).add ((entry x .one).mul (entry y .zero)))
      (F4.ofF2 (x.add y)) := F2.rec (F2.rec rfl rfl y) (F2.rec rfl rfl y) x

/-- NAE is the sum of the two column cubes. -/
theorem diagonalize (a b c : F2) :
    Eq ((column .zero a b c).add (column .one a b c)) (F4.ofF2 (nae ⟨a, b, c⟩)) :=
  F2.rec (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b)
    (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b) a

/-- Transformed equality vertex given the product on its legs. -/
def dual (a : F4) := F4.one.add a

/-- The two-leg tensor is diagonal. -/
theorem twoLegs (a b : F2) :
    Eq (dual ((root a).mul (root b))) (Bool.rec (motive := fun _ => F4)
      .zero (root a) (F2.beq a b)) := F2.rec (F2.rec rfl rfl b) (F2.rec rfl rfl b) a

/-- Product on an arbitrary list of frozen legs. -/
def suffix (k : Nat) (s : Nat → F2) :=
  Nat.rec (motive := fun _ => F4) F4.one (fun i p => p.mul (root (s i))) k

/-- A product of roots never vanishes. -/
theorem suffixUnit (k : Nat) (s : Nat → F2) : Not (Eq (suffix k s) .zero) :=
  have nz (i : F2) : Not (Eq (root i) .zero) :=
    fun e => Bool.false_ne_true ((congrArg F4.high e).symm.trans
      (F2.rec (motive := fun j => Eq (root j).high .true) rfl rfl i))
  Nat.rec (motive := fun i => Not (Eq (suffix i s) .zero))
    (fun e => F4.zero_ne_one e.symm) (fun i h e =>
      ((F4.mul_eq_zero_iff (suffix i s) (root (s i))).mp e).elim h (nz _)) k

/-- Only the identity product is excluded from support. -/
theorem support (p : F4) : Iff (Eq (dual p) .zero) (Eq p .one) :=
  ⟨fun h => (F4.add_add_self p .one).symm.trans
    (congrArg (fun x : F4 => x.add .one) ((F4.add_comm _ _).trans h)),
    fun h => congrArg dual h⟩

/-- For any degree at least three, distinct first legs admit a completion
for each assignment on the remaining frozen legs. -/
theorem branching (k : Nat) (s : Nat → F2) :
    Exists fun i => Not (Eq (dual ((((root .zero).mul (root .one)).mul (root i)).mul
      (suffix k s))) .zero) :=
  have test (p : F4) : Not (Eq p .zero) →
      Exists fun i => Not (Eq (dual ((root i).mul p)) .zero) :=
    F4.rec (fun h => False.elim (h rfl))
      (fun _ => ⟨.zero, fun e => Bool.false_ne_true (congrArg (F4.beq .zero) e)⟩)
      (fun _ => ⟨.zero, fun e => Bool.false_ne_true (congrArg (F4.beq .zero) e)⟩)
      (fun _ => ⟨.one, fun e => Bool.false_ne_true (congrArg (F4.beq .zero) e)⟩) p
  test _ (suffixUnit k s)

/-- Two free legs on opposite sides of a cut. -/
def corner (p : F4) (i j : F2) := dual (((root i).mul (root j)).mul p)

/-- The minor equals the frozen product itself. -/
theorem copyMinor (p : F4) :
    Eq (((corner p .zero .zero).mul (corner p .one .one)).add
      ((corner p .zero .one).mul (corner p .one .zero))) p :=
  F4.rec rfl rfl rfl rfl p

/-- Counts of products 1, ω and ω². Appending either root shifts the bins cyclically. -/
def histogram (n : Nat) : Prod Nat (Prod Nat Nat) :=
  Nat.rec (motive := fun _ => Prod Nat (Prod Nat Nat)) ⟨1, 0, 0⟩
    (fun _ x => ⟨x.snd.fst.add x.snd.snd, x.fst.add x.snd.snd, x.fst.add x.snd.fst⟩) n

open CycleDuality

/-- Product on a finite binary tuple, for counting all assignments at a vertex. -/
def legProduct (n : Nat) : Spin n → F4 :=
  Nat.rec (motive := fun m => Spin m → F4) (fun _ => .one)
    (fun m f x => (root (x (hd m))).mul (f (tail x))) n

/-- Direct count of tuples with the given product. -/
def productCount (n : Nat) (a : F4) :=
  spins n fun x => Bool.rec Int.zero Int.one (F4.beq (legProduct n x) a)

private theorem productStep (n : Nat) (a : F4) :
    Eq (productCount n.succ a)
      ((productCount n (F4.three.mul a)).add (productCount n (F4.two.mul a))) :=
  have remove (b : F2) (x y : F4) :
      Eq (F4.beq ((root b).mul x) y) (F4.beq x ((root b).inv.mul y)) :=
    F2.rec
      (F4.rec (F4.rec rfl rfl rfl rfl y) (F4.rec rfl rfl rfl rfl y)
        (F4.rec rfl rfl rfl rfl y) (F4.rec rfl rfl rfl rfl y) x)
      (F4.rec (F4.rec rfl rfl rfl rfl y) (F4.rec rfl rfl rfl rfl y)
        (F4.rec rfl rfl rfl rfl y) (F4.rec rfl rfl rfl rfl y) x) b
  have step (b : F2) :
      Eq (spins n (fun x => Bool.rec Int.zero Int.one
        (F4.beq (legProduct n.succ (cons b x)) a)))
        (productCount n ((root b).inv.mul a)) :=
    spins_congr _ _ (fun x => congrArg (Bool.rec (motive := fun _ => Int) Int.zero Int.one)
      (remove b (legProduct n x) a))
  Eq.map₂ Int.add (step .zero) (step .one)

/-- The recurrence counts actual assignments at each of the three nonzero products. -/
theorem productBins (n : Nat) :
    And (Eq (productCount n .one) (.ofNat (histogram n).fst))
      (And (Eq (productCount n .two) (.ofNat (histogram n).snd.fst))
        (Eq (productCount n .three) (.ofNat (histogram n).snd.snd))) :=
  Nat.rec (motive := fun k =>
    And (Eq (productCount k .one) (.ofNat (histogram k).fst))
      (And (Eq (productCount k .two) (.ofNat (histogram k).snd.fst))
        (Eq (productCount k .three) (.ofNat (histogram k).snd.snd))))
    ⟨rfl, rfl, rfl⟩ (fun k h =>
      ⟨(productStep k .one).trans
        ((Int.add_comm _ _).trans (Eq.map₂ Int.add h.right.left h.right.right)),
       (productStep k .two).trans (Eq.map₂ Int.add h.left h.right.right),
       (productStep k .three).trans
        ((Int.add_comm _ _).trans (Eq.map₂ Int.add h.left h.right.left))⟩) n

/-- Conjugate bins are equinumerous. -/
theorem balance (n : Nat) : Eq (histogram n).snd.fst (histogram n).snd.snd :=
  Nat.rec (motive := fun i => Eq (histogram i).snd.fst (histogram i).snd.snd)
    rfl (fun i h => congrArg (Nat.add (histogram i).fst) h.symm) n

/-- Every new leg doubles the mass. -/
theorem mass (n : Nat) :
    Eq ((histogram n).fst.add ((histogram n).snd.fst.add (histogram n).snd.snd))
      (Nat.pow 2 n) :=
  let total := fun x : Prod Nat (Prod Nat Nat) => x.fst.add (x.snd.fst.add x.snd.snd)
  Nat.rec (motive := fun i => Eq (total (histogram i)) (Nat.pow 2 i)) rfl (fun i h =>
    let a := (histogram i).fst
    let b := (histogram i).snd.fst
    let c := (histogram i).snd.snd
    let d := b.add c
    (congrArg d.add ((Nat.add_add_add_comm a c a b).trans
      (congrArg (a.add a).add (Nat.add_comm c b)))).trans
      ((Nat.add_comm d ((a.add a).add d)).trans ((Nat.add_assoc _ _ _).trans
        ((Nat.add_add_add_comm a d a d).symm.trans
          ((Eq.map₂ Nat.add h h).trans (Nat.mul_two _).symm))))) n

/-- The excess of the identity bin over either other bin alternates. -/
theorem alternating (n : Nat) :
    And (Eq (histogram (n.add n)).fst (histogram (n.add n)).snd.fst.succ)
      (Eq (histogram (n.add n).succ).snd.fst (histogram (n.add n).succ).fst.succ) :=
  let even := fun i => Eq (histogram i).fst (histogram i).snd.fst.succ
  let odd := fun i => Eq (histogram i).snd.fst (histogram i).fst.succ
  have step (i : Nat) (h : even i) : odd i.succ :=
    (congrArg (fun x => Nat.add x (histogram i).snd.snd) h).trans (Nat.succ_add _ _)
  have back (i : Nat) (h : odd i) : even i.succ :=
    (congrArg (fun x => Nat.add x (histogram i).snd.snd) h).trans (Nat.succ_add _ _)
  have e : even (n.add n) :=
    Nat.rec (motive := fun i => even (i.add i)) rfl (fun i h =>
      Eq.subst (motive := even) (Nat.succ_add i i.succ).symm
        (back (i.add i).succ (step _ h))) n
  ⟨e, step _ e⟩

/-- Curried clause test. -/
def test (a b c : F2) := nae ⟨a, b, c⟩

/-- Equality indicator. -/
def eqBit (a b : F2) := flipBit (a.add b)

/-- With both constants pinned, the unique output is the complement. -/
theorem notGate (a z : F2) :
    Eq ((test a z .zero).mul (test a z .one)) (eqBit z (flipBit a)) :=
  F2.rec (F2.rec rfl rfl z) (F2.rec rfl rfl z) a

/-- Three clauses force the unique conjunction output. -/
theorem andGate (a b z : F2) :
    let u := flipBit z
    Eq (((test a b u).mul (test a u .zero)).mul (test b u .zero)) (eqBit z (a.mul b)) :=
  F2.rec (F2.rec (F2.rec rfl rfl z) (F2.rec rfl rfl z) b)
    (F2.rec (F2.rec rfl rfl z) (F2.rec rfl rfl z) b) a

/-- Implication is independent of the reference bit. -/
theorem directedWire (a b s : F2) :
    Eq (test (a.add s) (b.add (flipBit s)) (flipBit s)) (flipBit (a.mul (flipBit b))) :=
  F2.rec (F2.rec (F2.rec rfl rfl s) (F2.rec rfl rfl s) b)
    (F2.rec (F2.rec rfl rfl s) (F2.rec rfl rfl s) b) a

/-- The same shear on all three legs yields even parity. -/
theorem parityShear (a b c : F2) :
    Eq (((flipBit a).add (flipBit b)).add (flipBit c)) (flipBit ((a.add b).add c)) :=
  F2.rec (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b)
    (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b) a

/-- Ternary disjunction. -/
def anyBit (a b c : F2) := flipBit (((flipBit a).mul (flipBit b)).mul (flipBit c))

/-- A clause splits into two complementary disjunctions with no auxiliary bits. -/
theorem twoClauses (a b c : F2) :
    Eq (test a b c) ((anyBit a b c).mul (anyBit (flipBit a) (flipBit b) (flipBit c))) :=
  F2.rec (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b)
    (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b) a

end Omega.TernaryTensorBridge

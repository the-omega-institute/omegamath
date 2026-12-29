/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Feedback.Tables

/-!
Omega original.

Agreement with a positive iterate of a singleton response gives an
affine gate. At depth one a turn on one axis and the cube of a turn
on another have a prescribed singleton as their commutator.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.Feedback

/-- Positive iterate, indexed by the number of steps after the first. -/
def iterate {X : Type} (f : X → X) (r : Nat) (x : X) : X := Nat.rec (f x) (fun _ y => f y) r

/-- Translation. -/
def shift (x : Point) : Word := ⟨.one, x⟩

/-- Dilation on one pair, allowing zero. -/
def scale (i : Axis) (a : F4) : Word :=
  ⟨Axis.rec ⟨a, .one, .one⟩ ⟨.one, a, .one⟩ ⟨.one, .one, a⟩ i, .zero⟩

/-- Positive power. -/
def power (a : F4) (r : Nat) : F4 := Nat.rec a (fun _ y => a.mul y) r

/-- Agreement gate in affine coordinates. -/
def gate (d : Point) (i : Axis) (b : Bool) (r : Nat) : Word :=
  (shift .one).comp (scale i (F4.one.add (power ((d.get i).mul (bit b)) r)))

/-- Compare input bits with the output of a repeated singleton response. -/
def compare (f : Law) (i : Axis) (b : Bool) (k : Nat) (x : Point) :=
  Point.one.add (x.add (iterate (f (edge i b)) k x))

private theorem iterateMul (i : Axis) (a : F4) (r : Nat) (x : Point) :
    Eq (iterate (isolated i a).mul r x) ((isolated i (power a r)).mul x) :=
  Nat.rec (motive := fun r =>
    Eq (iterate (isolated i a).mul r x) ((isolated i (power a r)).mul x)) rfl
    (fun r ih =>
      have step (t : F4) : Eq ((isolated i a).mul ((isolated i t).mul x))
          ((isolated i (a.mul t)).mul x) :=
        Axis.rec (congrArg (fun z => Point.mk z .zero .zero) (F4.mul_assoc _ _ x.first).symm)
          (congrArg (fun z => Point.mk .zero z .zero) (F4.mul_assoc _ _ x.second).symm)
          (congrArg (Point.mk .zero .zero) (F4.mul_assoc _ _ x.third).symm) i
      (congrArg (isolated i a).mul ih).trans (step (power a r))) r

/-- The gate realizes actual bitwise agreement, for every positive iterate. -/
theorem agreementWord {f : Law} {d : Point} (h : ∀ x y, Eq (f x y) (law d x y))
    (i : Axis) (b : Bool) (r : Nat) (x : Point) :
    Eq (compare f i b r x) ((gate d i b r).act x) :=
  let a := (d.get i).mul (bit b)
  have step (y : Point) : Eq (f (edge i b) y) ((isolated i a).mul y) :=
    (h _ _).trans (congrArg (fun z : Point => z.mul y) (isolateMul d i (bit b)))
  have eq : Eq (iterate (f (edge i b)) r x) (iterate (isolated i a).mul r x) :=
    Nat.rec (motive := fun j => Eq (iterate (f (edge i b)) j x)
      (iterate (isolated i a).mul j x)) (step x)
      (fun _ ih => (congrArg (f (edge i b)) ih).trans (step _)) r
  have localEq (u t : F4) :
      Eq (F4.one.add (t.add (u.mul t))) (((F4.one.add u).mul t).add .one) :=
    F4.rec (F4.rec rfl rfl rfl rfl t) (F4.rec rfl rfl rfl rfl t)
      (F4.rec rfl rfl rfl rfl t) (F4.rec rfl rfl rfl rfl t) u
  have form (u : F4) : Eq (Point.one.add (x.add ((isolated i u).mul x)))
      (((shift .one).comp (scale i (F4.one.add u))).act x) :=
    Axis.rec (Point.ext (Axis.rec (localEq u x.first) (localEq .zero x.second)
      (localEq .zero x.third)))
      (Point.ext (Axis.rec (localEq .zero x.first) (localEq u x.second) (localEq .zero x.third)))
      (Point.ext (Axis.rec (localEq .zero x.first) (localEq .zero x.second) (localEq u x.third))) i
  (congrArg (fun t => Point.one.add (x.add t)) (eq.trans (iterateMul i a r x))).trans (form _)

/-- Least composition-closed class containing the unit and all permitted gates. -/
def Generated (d : Point) (k : Nat) (P : Word) : Prop :=
  ∀ S : Word → Prop, S .unit → (∀ i b r, Nat.lt r k → S (gate d i b r)) →
    (∀ A B, S A → S B → S (A.comp B)) → S P

variable {d : Point} {k l : Nat} {P Q : Word}

/-- Empty product. -/
theorem unit : Generated d k .unit := fun _ u _ _ => u

/-- Single permitted gate. -/
theorem generator (i : Axis) (b : Bool) (r : Nat) (h : Nat.lt r k) :
    Generated d k (gate d i b r) := fun _ _ g _ => g i b r h

/-- Concatenation of products. -/
theorem Generated.comp (h : Generated d k P) (g : Generated d k Q) :
    Generated d k (P.comp Q) := fun S u a c => c _ _ (h S u a c) (g S u a c)

/-- Raising the depth bound retains every product. -/
theorem Generated.mono (h : Generated d k P) (e : Nat.le k l) : Generated d l P :=
  fun S u g c => h S u (fun i b r t => g i b r (Nat.le_trans t e)) c

/-- A turn with a nontrivial multiplier on exactly one pair. -/
def turn (i : Axis) (b : Bool) : Word := ⟨Point.one.add (edge i b), .one⟩

/-- Third power by composition. -/
def cube (A : Word) := (A.comp A).comp A

/-- Every axis has at least one orientation available at depth one. -/
theorem turnAvailable (h : Valid d) (i : Axis) : Exists fun b => Generated d 1 (turn i b) :=
  have choice (a : F4) : Not (Eq a .zero) →
      Exists fun c => Exists fun b => Eq (a.mul (bit c)) (bit b) :=
    F4.rec (fun n => False.elim (n rfl)) (fun _ => ⟨.false, .false, rfl⟩)
      (fun _ => ⟨.false, .true, rfl⟩) (fun _ => ⟨.true, .false, rfl⟩) a
  let ⟨c, b, e⟩ := choice _ (h i)
  have form : Eq ((shift .one).comp (scale i (F4.one.add (bit b)))) (turn i b) :=
    Axis.rec (Bool.rec rfl rfl b) (Bool.rec rfl rfl b) (Bool.rec rfl rfl b) i
  ⟨b, Eq.subst (motive := Generated d 1)
    ((congrArg (fun t => (shift .one).comp (scale i (F4.one.add t))) e).trans form)
      (generator (d := d) i c 0 (Nat.le_refl 1))⟩

/-- All three slopes of a turn are nonzero. -/
theorem turnRev (i : Axis) (b : Bool) : (turn i b).IsReversible :=
  have test (j : Axis) : Eq (((turn i b).axis j).mult.beq .zero) .false :=
    Axis.rec (Bool.rec (Axis.rec rfl rfl rfl j) (Axis.rec rfl rfl rfl j) b)
      (Bool.rec (Axis.rec rfl rfl rfl j) (Axis.rec rfl rfl rfl j) b)
      (Bool.rec (Axis.rec rfl rfl rfl j) (Axis.rec rfl rfl rfl j) b) i
  fun j e => Bool.false_ne_true ((test j).symm.trans ((F4.beq_eq_true_iff _ _).mpr e))

/-- Rotate pair indices. -/
def nextAxis : Axis → Axis := Axis.rec .second .third .first

private def orientTurn (i : Axis) (b c : Bool) :=
  let t := turn i c
  Bool.rec (motive := fun _ => Word) t (t.comp t) (b.xor c)

private theorem orientClosed {S : Word → Prop} {i : Axis} {c : Bool} (b : Bool)
    (h : S (turn i c)) (sq : S ((turn i c).comp (turn i c))) : S (orientTurn i b c) :=
  Bool.rec (motive := fun t => S (Bool.rec (motive := fun _ => Word)
    (turn i c) ((turn i c).comp (turn i c)) t)) h sq (b.xor c)

private theorem switch (i : Axis) (b c u : Bool) :
    let A := orientTurn i b c
    let B := cube (turn (nextAxis i) u)
    Eq (A.comp B) ((shift (edge i b)).comp (B.comp A)) :=
  Axis.rec
    (Bool.rec (Bool.rec (Bool.rec rfl rfl u) (Bool.rec rfl rfl u) c)
      (Bool.rec (Bool.rec rfl rfl u) (Bool.rec rfl rfl u) c) b)
    (Bool.rec (Bool.rec (Bool.rec rfl rfl u) (Bool.rec rfl rfl u) c)
      (Bool.rec (Bool.rec rfl rfl u) (Bool.rec rfl rfl u) c) b)
    (Bool.rec (Bool.rec (Bool.rec rfl rfl u) (Bool.rec rfl rfl u) c)
      (Bool.rec (Bool.rec rfl rfl u) (Bool.rec rfl rfl u) c) b) i

/-- A cube on the next axis and a suitably oriented turn differ on
swapping their order by exactly the requested translation. -/
theorem commutator (h : Valid d) (i : Axis) (b : Bool) :
    Exists fun A : Word => Exists fun B : Word =>
      And (Generated d 1 A) (And (Generated d 1 B) (And A.IsReversible
        (And B.IsReversible (Eq (A.comp B) ((shift (edge i b)).comp (B.comp A)))))) :=
  let ⟨c, g⟩ := turnAvailable h i
  let ⟨u, v⟩ := turnAvailable h (nextAxis i)
  let R := turnRev i c
  let S := turnRev (nextAxis i) u
  ⟨orientTurn i b c, cube (turn (nextAxis i) u), orientClosed b g (g.comp g),
    (v.comp v).comp v, orientClosed b R (R.comp R), (S.comp S).comp S, switch i b c u⟩

/-- Singleton witness using two reversible depth-one products. -/
theorem witness (h : Valid d) (i : Axis) (b : Bool) :
    Exists fun A : Word => Exists fun B : Word =>
      And (Generated d 1 A) (And (Generated d 1 B) (And A.IsReversible
        (And B.IsReversible (∀ x, Eq (((A.comp B).act x).add ((B.comp A).act x)) (edge i b))))) :=
  let ⟨A, B, f, g, R, S, e⟩ := commutator h i b
  have delta (a t : F4) : Eq ((a.add t).add a) t :=
    (congrArg (fun v : F4 => v.add a) (F4.add_comm a t)).trans (F4.add_add_self t a)
  have undo (z t : Point) : Eq (((shift t).act z).add z) t :=
    Point.ext (Axis.rec (delta _ _) (delta _ _) (delta _ _))
  ⟨A, B, f, g, R, S, fun x =>
    (congrArg (fun z => Point.add z ((B.comp A).act x))
      ((congrArg (fun P : Word => P.act x) e).trans (Word.act_comp _ _ _))).trans (undo _ _)⟩

end Omega.ClosedWord.Feedback

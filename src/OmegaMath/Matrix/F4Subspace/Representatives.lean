/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Matrix.F4Subspace.NormalForm

/-!
Omega original.

The twenty-one lines of the three-dimensional space over the field with four elements, and one
chosen projection onto each of them.

Identify `(c₀, c₁, c₂)` with `c₀ + c₁ t + c₂ t²`, where `t³ = ω`. The projection chosen for the
line through `p` is `x ↦ p Tr(x / p)`, where `Tr` is the coefficient of `1`. Here these maps are
given by explicit coordinates, and all facts about them are finite checks over lines or vectors.
-/

noncomputable section

@[expose] public section

namespace Omega.F4Subspace

open M3

/-- The twenty-one lines, each named by its direction vector whose first nonzero coordinate is
one: `(1, y, z)`, `(0, 1, z)` or `(0, 0, 1)`. -/
inductive Line : Type where
  | first (y z : F4)
  | second (z : F4)
  | third

namespace Line

/-- The direction vector whose first nonzero coordinate is one. -/
def direction : Line → V3 :=
  Line.rec (fun y z => ⟨.one, y, z⟩) (fun z => ⟨.zero, .one, z⟩) ⟨.zero, .zero, .one⟩

/-- The test whether a Boolean property holds for all lines. -/
def all (f : Line → Bool) : Bool :=
  (F4.all (fun y => F4.all (fun z => f (first y z)))).and
    ((F4.all (fun z => f (second z))).and (f third))

/-- A property that passes the test holds for every line. -/
theorem of_all {f : Line → Bool} (h : Eq (all f) .true) (l : Line) : Eq (f l) .true :=
  have h₁ := (BinaryCochain.and_eq_true_iff _ _).mp h
  have h₂ := (BinaryCochain.and_eq_true_iff _ _).mp h₁.right
  Line.rec (motive := fun l => Eq (f l) .true)
    (fun y => (F4.all_eq_true_iff _).mp ((F4.all_eq_true_iff _).mp h₁.left y))
    ((F4.all_eq_true_iff _).mp h₂.left) h₂.right l

end Line

/-- The norm `c₀³ + ω c₁³ + ω² c₂³ + ω c₀ c₁ c₂` of `c₀ + c₁ t + c₂ t²`. -/
def norm (p : V3) : F4 :=
  let cube := fun c : F4 => (c.mul c).mul c
  (((cube p.x).add (F4.two.mul (cube p.y))).add (F4.three.mul (cube p.z))).add
    (F4.two.mul ((p.x.mul p.y).mul p.z))

/-- The row of the map `x ↦ Tr(x / p)`. -/
def traceRow (p : V3) : V3 :=
  V3.smul (norm p).inv
    ⟨(p.x.mul p.x).add (F4.two.mul (p.y.mul p.z)),
      F4.two.mul ((p.y.mul p.y).add (p.x.mul p.z)),
      F4.two.mul ((F4.two.mul (p.z.mul p.z)).add (p.x.mul p.y))⟩

/-- The matrix of the multiplication by `c₀ + c₁ t + c₂ t²`, where `t³ = ω`, in the basis
`1, t, t²`. -/
def multiplication (p : V3) : M3 :=
  ⟨⟨p.x, F4.two.mul p.z, F4.two.mul p.y⟩, ⟨p.y, p.x, F4.two.mul p.z⟩, ⟨p.z, p.y, p.x⟩⟩

/-- The line through a vector; for the zero vector the value is `third`. -/
def lineOf (v : V3) : Line :=
  Bool.rec (Line.first (v.x.inv.mul v.y) (v.x.inv.mul v.z))
    (Bool.rec (Line.second (v.y.inv.mul v.z)) .third (v.y.beq .zero)) (v.x.beq .zero)

/-- The line of `p` such that the plane of a given row is the kernel of `x ↦ Tr(x / p)`. -/
def lineOfRow (a : V3) : Line :=
  let y := F4.three.mul a.z
  let z := F4.three.mul a.y
  lineOf ⟨(a.x.mul a.x).add (F4.two.mul (y.mul z)),
    (F4.two.mul (z.mul z)).add (a.x.mul y), (y.mul y).add (a.x.mul z)⟩

private theorem implies {a b : Bool} (h : Eq (a.not.or b) .true) (ha : Eq a .true) : Eq b .true :=
  Bool.rec (motive := fun a => Eq (a.not.or b) .true → Eq a .true → Eq b .true)
    (fun _ e => False.elim (Bool.ne_false_of_eq_true e rfl)) (fun h _ => h) a h ha

/-- One of two Boolean values is true when their disjunction is. -/
theorem or_eq_true {a b : Bool} (h : Eq (a.or b) .true) :
    Or (Eq a .true) (Eq b .true) :=
  Bool.rec (motive := fun a => Eq (a.or b) .true → Or (Eq a .true) (Eq b .true))
    Or.inr (fun _ => Or.inl rfl) a h

/-- The test whether a Boolean property holds for all vectors. -/
def allVectors (f : V3 → Bool) : Bool :=
  F4.all (fun x => F4.all (fun y => F4.all (fun z => f ⟨x, y, z⟩)))

/-- A property that passes the test holds for every vector. -/
theorem of_allVectors {f : V3 → Bool} (h : Eq (allVectors f) .true) (v : V3) :
    Eq (f v) .true :=
  (F4.all_eq_true_iff _).mp ((F4.all_eq_true_iff _).mp ((F4.all_eq_true_iff _).mp h v.x) v.y) v.z

/-- For a nonzero vector `p`, the row of `p` sends the product `p u` to the coefficient of `1`
in `u`, so it is the map `x ↦ Tr(x / p)`. -/
theorem traceRow_multiplication {p : V3} (h : Not (Eq p .zero)) (u : V3) :
    Eq ((traceRow p).pair ((multiplication p).act u)) u.x :=
  have check := (or_eq_true (of_allVectors (f := fun p => (V3.beq p .zero).or
    (V3.beq (rowMul (traceRow p) (multiplication p)) V3.e₁)) rfl p)).elim
      (fun e => False.elim (h ((V3.beq_eq_true_iff _ _).mp e))) (V3.beq_eq_true_iff _ _).mp
  (rowMul_pair _ _ u).symm.trans ((congrArg (fun a => V3.pair a u) check).trans
    ((V3.pair_comm _ _).trans (V3.pair_e₁ u)))

/-- The projection onto the line of `p` does not change when `p` is replaced by the direction
vector of its line. -/
theorem outer_traceRow {p : V3} (h : Not (Eq p .zero)) :
    Eq (outer p (traceRow p)) (outer (lineOf p).direction (traceRow (lineOf p).direction)) :=
  (or_eq_true (of_allVectors (f := fun p => (V3.beq p .zero).or
    (M3.beq (outer p (traceRow p))
      (outer (lineOf p).direction (traceRow (lineOf p).direction)))) rfl p)).elim
      (fun e => False.elim (h ((V3.beq_eq_true_iff _ _).mp e))) (M3.beq_eq_true_iff _ _).mp

/-- The row chosen for a line takes the value one on its direction. -/
theorem traceRow_direction (l : Line) : Eq ((traceRow l.direction).pair l.direction) .one :=
  (F4.beq_eq_true_iff _ _).mp (Line.of_all
    (f := fun l => F4.beq ((traceRow l.direction).pair l.direction) .one) rfl l)

/-- Every vector is a multiple of the direction of its line. -/
theorem eq_smul_direction (v : V3) :
    Eq v (V3.smul ((traceRow (lineOf v).direction).pair v) (lineOf v).direction) :=
  (V3.beq_eq_true_iff _ _).mp (of_allVectors (f := fun v => V3.beq v
    (V3.smul ((traceRow (lineOf v).direction).pair v) (lineOf v).direction)) rfl v)

/-- Every row is a multiple of the row chosen for one of the lines. -/
theorem eq_smul_traceRow (a : V3) :
    Eq a (V3.smul (a.pair (lineOfRow a).direction) (traceRow (lineOfRow a).direction)) :=
  (V3.beq_eq_true_iff _ _).mp (of_allVectors (f := fun a => V3.beq a
    (V3.smul (a.pair (lineOfRow a).direction) (traceRow (lineOfRow a).direction))) rfl a)

private theorem scalar_ne {c : F4} (h : Not (Eq c .zero)) : Eq (c.beq .zero).not .true :=
  F4.rec (motive := fun c => Not (Eq c .zero) → Eq (c.beq .zero).not .true)
    (fun h => False.elim (h rfl)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) c h

/-- A Boolean code that separates lines. -/
private def same (l m : Line) : Bool := V3.beq l.direction m.direction

private theorem eq_of_same {l m : Line} (h : Eq (same l m) .true) : Eq l m :=
  have clash {p : Prop} (e : Eq F4.zero F4.one) : p := False.elim (F4.zero_ne_one e)
  Line.rec (motive := fun l => Eq l.direction m.direction → Eq l m)
    (fun y z => Line.rec (motive := fun m => Eq (Line.first y z).direction m.direction →
        Eq (Line.first y z) m)
      (fun _ _ e => Eq.map₂ Line.first (congrArg V3.y e) (congrArg V3.z e))
      (fun _ e => clash (congrArg V3.x e).symm) (fun e => clash (congrArg V3.x e).symm) m)
    (fun z => Line.rec (motive := fun m => Eq (Line.second z).direction m.direction →
        Eq (Line.second z) m)
      (fun _ _ e => clash (congrArg V3.x e)) (fun _ e => congrArg Line.second (congrArg V3.z e))
      (fun e => clash (congrArg V3.y e).symm) m)
    (Line.rec (motive := fun m => Eq Line.third.direction m.direction → Eq Line.third m)
      (fun _ _ e => clash (congrArg V3.x e)) (fun _ e => clash (congrArg V3.y e))
      (fun _ => rfl) m)
    l ((V3.beq_eq_true_iff _ _).mp h)

private theorem line_check {f : Line → F4 → Line}
    (h : Eq (Line.all (fun l => F4.all (fun c =>
      (c.beq .zero).not.not.or (same (f l c) l)))) .true)
    (l : Line) {c : F4} (hc : Not (Eq c .zero)) : Eq (f l c) l :=
  eq_of_same (implies ((F4.all_eq_true_iff _).mp (Line.of_all h l) c) (scalar_ne hc))

/-- A nonzero multiple of the direction of a line belongs to that line. -/
theorem lineOf_smul (l : Line) {c : F4} (hc : Not (Eq c .zero)) :
    Eq (lineOf (V3.smul c l.direction)) l :=
  line_check (f := fun l c => lineOf (V3.smul c l.direction)) rfl l hc

/-- A nonzero multiple of the row chosen for a line belongs to that line. -/
theorem lineOfRow_smul (l : Line) {c : F4} (hc : Not (Eq c .zero)) :
    Eq (lineOfRow (V3.smul c (traceRow l.direction))) l :=
  line_check (f := fun l c => lineOfRow (V3.smul c (traceRow l.direction))) rfl l hc

/-- For two different lines the trace of the product of the chosen projections is not one. -/
theorem trace_ne_one {l m : Line} (h : Not (Eq l m)) :
    Not (Eq (((traceRow l.direction).pair m.direction).mul
      ((traceRow m.direction).pair l.direction)) .one) :=
  fun e => h (eq_of_same (implies (Line.of_all (Line.of_all
    (f := fun l => Line.all (fun m => (F4.beq (((traceRow l.direction).pair m.direction).mul
      ((traceRow m.direction).pair l.direction)) .one).not.or (same l m))) rfl l) m)
    ((F4.beq_eq_true_iff _ _).mpr e)))

end Omega.F4Subspace

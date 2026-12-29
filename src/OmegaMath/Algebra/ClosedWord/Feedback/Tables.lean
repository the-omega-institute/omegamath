/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Feedback.Blocks

/-!
Omega original.

Classification of labelled operations. Each nonzero local row is a
permutation. Associativity forces a row fixing any nonzero entry to be
the identity. The two remaining permutations are the field rotations.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.Feedback

variable {f : Law}

/-- Products supported on a single pair stay there. -/
theorem Tests.product (h : Tests f) (i : Axis) (a b : F4) :
    Eq (f (isolated i a) (isolated i b)) (isolated i (table f i a b)) :=
  let v := f (isolated i a) (isolated i b)
  Point.ext (fun j => (axisSplit i j).elim
    (fun e => Eq.subst (motive := fun j => Eq (v.get j) ((isolated i (table f i a b)).get j))
      e (coord _ _).symm)
    (fun n => (h.blocks j _ _).trans
      ((congrArg (fun x => table f j x ((isolated i b).get j)) (away i j n a)).trans
        ((congrArg (fun x => (f x (isolated j ((isolated i b).get j))).get j) (empty j)).trans
          ((congrArg (fun x : Point => x.get j) (h.left _)).trans
            ((zeroCoord j).trans (away _ _ n _).symm))))))

/-- A nonzero local argument gives an injective row. -/
theorem Tests.row (h : Tests f) (i : Axis) (a : F4) (ha : Not (Eq a .zero))
    (x y : F4) (p : Eq (table f i a x) (table f i a y)) : Eq x y :=
  have e := (h.product i a x).trans ((congrArg (isolated i) p).trans (h.product i a y).symm)
  have live (b) : Not (Eq (f (isolated i a) (edge i b)) .zero) :=
    fun z => ha ((coord i a).symm.trans
      ((h.flip.cancel i b (z.trans (h.left _).symm)).trans (zeroCoord i)))
  have eq := bits _ _ (fun b => h.detect _ _ _ e i b (live b))
  (coord i x).symm.trans (eq.trans (coord _ _))

private theorem Tests.rowZero (h : Tests f) (i : Axis) (a : F4) :
    Eq (table f i a .zero) .zero :=
  (congrArg (fun x => (f (isolated i a) x).get i) (empty i)).trans
    ((congrArg (fun x : Point => x.get i) (h.right _)).trans (zeroCoord i))

/-- A nonzero fixed entry forces the identity row by associativity. -/
theorem Tests.fixed (h : Tests f) (i : Axis) (a t : F4)
    (n : Not (Eq t .zero)) (e : Eq (table f i a t) t) (y : F4) : Eq (table f i a y) y :=
  let ⟨x, p⟩ := onto _ (h.row i t n) y
  let u := isolated i
  have q := (congrArg (f (u a)) (h.product i t x).symm).trans
    ((h.assoc (u a) (u t) (u x)).symm.trans (congrArg (fun v => f v (u x))
      ((h.product i a t).trans (congrArg u e))))
  (congrArg (table f i a) p.symm).trans ((congrArg (fun v : Point => v.get i) q).trans p)

/-- The only possible derangements of the three nonzero entries are rotations. -/
theorem translation (g : F4 → F4) (z : Eq (g .zero) .zero)
    (inj : ∀ x y, Eq (g x) (g y) → Eq x y)
    (fixed : ∀ t, Not (Eq t .zero) → Eq (g t) t → ∀ y, Eq (g y) y) (y : F4) :
    Eq (g y) ((g .one).mul y) :=
  have id (t) (n : Eq (F4.beq .zero t) .false) (p : Eq ((g t).beq t) .true) :
      Eq (g y) ((g .one).mul y) :=
    have u := fixed t (fun q => Bool.false_ne_true
      (n.symm.trans (congrArg (F4.beq .zero) q))) ((F4.beq_eq_true_iff _ _).mp p)
    (u y).trans (congrArg (fun x : F4 => x.mul y) (u .one).symm)
  have t := rowCheck (fun a b c => (collision a b c).or
    ((a.beq .one).or ((b.beq .two).or ((c.beq .three).or
      ((b.beq (a.mul .two)).and (c.beq (a.mul .three))))))) rfl (g .one) (g .two) (g .three)
  (Bool.or_eq_true_iff.mp t).elim (fun e => False.elim (noCollision g z inj e))
    (fun k => (Bool.or_eq_true_iff.mp k).elim (id .one rfl)
      (fun k => (Bool.or_eq_true_iff.mp k).elim (id .two rfl)
        (fun k => (Bool.or_eq_true_iff.mp k).elim (id .three rfl)
          (fun k =>
            let ⟨u, v⟩ := Bool.and_eq_true_iff.mp k
            F4.rec (z.trans (F4.mul_zero _).symm) (F4.mul_one _).symm
              ((F4.beq_eq_true_iff _ _).mp u) ((F4.beq_eq_true_iff _ _).mp v) y))))

/-- Local multiplication is scalar in its second input. -/
theorem Tests.scalar (h : Tests f) (i : Axis) (a b : F4) :
    Eq (table f i a b) ((table f i a .one).mul b) :=
  match F4.decEq a .zero with
  | .isTrue e =>
    have z (t : F4) : Eq (table f i a t) .zero :=
      (congrArg (fun x => (f x (isolated i t)).get i)
        ((congrArg (isolated i) e).trans (empty i))).trans
          ((congrArg (fun x : Point => x.get i) (h.left _)).trans (zeroCoord i))
    (z b).trans (congrArg (fun x : F4 => x.mul b) (z .one).symm)
  | .isFalse n => translation _ (h.rowZero i a) (h.row i a n) (h.fixed i a) b

/-- Multiplication twisted by a fixed coefficient vector. -/
def law (d : Point) : Law := fun x y => (d.mul x).mul y

/-- Each coefficient is nonzero. -/
def Valid (d : Point) : Prop := ∀ i, Not (Eq (d.get i) .zero)

/-- Evaluation of the twisted product. -/
theorem lawCoord (d x y : Point) (i : Axis) :
    Eq ((law d x y).get i) (((d.get i).mul (x.get i)).mul (y.get i)) :=
  (Point.get_map₂ F4.mul _ _ i).trans
    (congrArg (fun v : F4 => v.mul (y.get i)) (Point.get_map₂ F4.mul d x i))

/-- The product of the full graph with itself recovers every coefficient. -/
theorem Tests.classify (h : Tests f) :
    And (Valid (f .one .one)) (∀ x y, Eq (f x y) (law (f .one .one) x y)) :=
  have one (i) : Eq ((f .one .one).get i) (table f i .one .one) :=
    (h.blocks i _ _).trans
      (Eq.map₂ (table f i) (Point.get_const .one i) (Point.get_const .one i))
  ⟨fun i e => F4.zero_ne_one (h.row i .one (fun p => F4.zero_ne_one p.symm) _ _
      ((h.rowZero i .one).trans (e.symm.trans (one i)))),
    fun x y => Point.ext (fun i => (h.blocks i x y).trans
      ((h.scalar i _ _).trans ((congrArg (fun a : F4 => a.mul (y.get i))
        ((h.flip.scalar i .one (x.get i)).trans
          (congrArg (fun a : F4 => a.mul (x.get i)) (one i).symm))).trans
            (lawCoord _ _ _ _).symm)))⟩

/-- Swapping arguments leaves a twisted product unchanged. -/
theorem comm (d x y : Point) : Eq (law d x y) (law d y x) :=
  have swap (k a b : F4) : Eq ((k.mul a).mul b) ((k.mul b).mul a) :=
    (F4.mul_assoc _ _ _).trans
      ((congrArg k.mul (F4.mul_comm _ _)).trans (F4.mul_assoc _ _ _).symm)
  Point.ext (fun i => (lawCoord _ _ _ i).trans ((swap _ _ _).trans (lawCoord _ _ _ _).symm))

/-- Multiplying a singleton isolates one scalar. -/
theorem isolateMul (x : Point) (i : Axis) (a : F4) :
    Eq (x.mul (isolated i a)) (isolated i ((x.get i).mul a)) :=
  Axis.rec (Eq.map₂ (Point.mk (x.first.mul a)) (F4.mul_zero _) (F4.mul_zero _))
    (Eq.map₂ (fun u v => Point.mk u (x.second.mul a) v) (F4.mul_zero _) (F4.mul_zero _))
    (Eq.map₂ (fun u v => Point.mk u v (x.third.mul a)) (F4.mul_zero _) (F4.mul_zero _)) i

private theorem detects (d : Point) : Detect (law d) :=
  fun a x y e i b n =>
    let t := (d.get i).mul (a.get i)
    have nz : Not (Eq t .zero) :=
      fun p => n ((isolateMul (d.mul a) i (bit b)).trans
        ((congrArg (fun z : F4 => isolated i (z.mul (bit b)))
          ((Point.get_map₂ F4.mul d a i).trans p)).trans (empty i)))
    have undo (x : F4) : Eq (t.inv.mul (t.mul x)) x :=
      (F4.mul_assoc _ _ _).symm.trans (congrArg (fun z : F4 => z.mul x)
        ((F4.mul_comm _ _).trans ((F4.mul_inv_iff t).mpr nz)))
    have u := (lawCoord d a x i).symm.trans
      ((congrArg (fun z : Point => z.get i) e).trans (lawCoord d a y i))
    congrArg (fun z => readBit z b)
      ((undo _).symm.trans ((congrArg t.inv.mul u).trans (undo _)))

private theorem assoc (d x y z : Point) :
    Eq (law d (law d x y) z) (law d x (law d y z)) :=
  have step (k a b c : F4) :
      Eq ((k.mul ((k.mul a).mul b)).mul c) ((k.mul a).mul ((k.mul b).mul c)) :=
    (congrArg (fun t : F4 => t.mul c)
      ((F4.mul_assoc k (k.mul a) b).symm.trans
        ((congrArg (fun t : F4 => t.mul b) (F4.mul_comm k (k.mul a))).trans
          (F4.mul_assoc _ _ _)))).trans (F4.mul_assoc _ _ _)
  Point.ext (Axis.rec (step d.first x.first y.first z.first)
    (step d.second x.second y.second z.second) (step d.third x.third y.third z.third))

/-- Every nonvanishing coefficient vector gives an admissible operation. -/
theorem converse {d : Point} (h : Valid d) : Tests (law d) :=
  have right (x : Point) : Eq (law d x .zero) .zero :=
    Point.ext (Axis.rec (F4.mul_zero _) (F4.mul_zero _) (F4.mul_zero _))
  have nz (b : Bool) : Not (Eq (bit b) .zero) :=
    fun e => Bool.false_ne_true ((congrArg F4.high e).symm.trans
      (Bool.rec (motive := fun b => Eq (bit b).high .true) rfl rfl b))
  have pair (i j : Axis) (b c : Bool) :
      Eq (law d (edge i b) (edge j c))
        (isolated j (((d.get j).mul ((edge i b).get j)).mul (bit c))) :=
    (isolateMul _ _ _).trans (congrArg (fun t : F4 => isolated j (t.mul (bit c)))
      (Point.get_map₂ F4.mul _ _ _))
  ⟨assoc d, fun x => (comm _ _ _).trans (right x), right, detects d,
    fun a x y e i b n => detects d a x y ((comm _ _ _).trans (e.trans (comm _ _ _))) i b
      (fun p => n ((comm _ _ _).trans p)),
    fun i b c e =>
      have u := (coord i _).symm.trans ((congrArg (fun z : Point => z.get i)
        ((pair i i b c).symm.trans e)).trans (zeroCoord i))
      ((F4.mul_eq_zero_iff _ _).mp u).elim
        (fun v => ((F4.mul_eq_zero_iff _ _).mp v).elim (h i)
          (fun q => nz b ((coord i _).symm.trans q))) (nz c),
    fun i j n b c => (pair i j b c).trans
      ((congrArg (fun t : F4 => isolated j (t.mul (bit c)))
        ((congrArg (d.get j).mul (away i j n (bit b))).trans (F4.mul_zero _))).trans (empty j))⟩

/-- Recovery distinguishes the labelled laws pointwise. -/
theorem recover (d : Point) : Eq (law d .one .one) d :=
  have step (a : F4) := (F4.mul_one (a.mul .one)).trans (F4.mul_one a)
  Point.ext (Axis.rec (step _) (step _) (step _))

/-- Equal tables have equal parameters. -/
theorem unique {d k : Point} (p : ∀ x y, Eq (law d x y) (law k x y)) : Eq d k :=
  (recover d).symm.trans ((p _ _).trans (recover k))

open FiniteCount

/-- Exactly 27 labelled associative tables, compared pointwise. -/
theorem count27 : HasCount (fun f g : Law => ∀ x y, Eq (f x y) (g x y)) Tests 27 :=
  have nz : HasCount Eq (fun a : F4 => Not (Eq a .zero)) 3 :=
    AxisMap.hasCount_nonzero
  have params : HasCount Eq Valid 27 :=
    HasCount.image eqEquivalence (HasCount.functions_eq eqEquivalence Axis.hasNumbering nz
      (fun _ _ e => Eq.subst (motive := fun a => Not (Eq a .zero)) e))
      (fun u => Point.mk (u .first) (u .second) (u .third))
      (fun _ h => Axis.rec (h .first) (h .second) (h .third))
      (fun _ _ _ _ e => Point.ext (Axis.rec (e .first) (e .second) (e .third)))
      (fun _ _ _ _ e => Axis.rec (congrArg Point.first e) (congrArg Point.second e)
        (congrArg Point.third e))
      (fun x h => ⟨x.get, h, rfl⟩)
  HasCount.image ⟨fun _ _ _ => rfl, fun h x y => (h x y).symm,
    fun h k x y => (h x y).trans (k x y)⟩ params law
    (fun _ h => converse h) (fun _ _ _ _ e x y => congrArg (fun d => law d x y) e)
    (fun _ _ _ _ e => unique e) (fun f h => ⟨f .one .one, h.classify.left, h.classify.right⟩)

end Omega.ClosedWord.Feedback

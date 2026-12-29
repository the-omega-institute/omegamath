/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Bool
public import OmegaMath.Algebra.ClosedWord.Factorization

/-!
Omega original.

Block decomposition from two-sided detection. The labels of a pair are
zero for the empty pair, one for the full pair and the other two field
elements for the individual edges. The operation need not be linear.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.Feedback

/-- Supported on one pair. -/
def isolated (i : Axis) (a : F4) : Point :=
  Axis.rec ⟨a, .zero, .zero⟩ ⟨.zero, a, .zero⟩ ⟨.zero, .zero, a⟩ i

/-- Codes of singleton edges. -/
def bit (b : Bool) : F4 := Bool.rec .two .three b

/-- Singleton graph in pair coordinates. -/
def edge (i : Axis) (b : Bool) := isolated i (bit b)

/-- Membership at one of the two edges. -/
def readBit (a : F4) (b : Bool) : Bool := Bool.rec (a.high.xor a.low) a.low b

/-- Pack two membership bits. -/
def digit (a b : Bool) : F4 :=
  Bool.rec (motive := fun _ => F4) (Bool.rec .zero .three b) (Bool.rec .two .one b) a

/-- Membership determines a pair. -/
theorem bits (a c : F4) (h : ∀ b, Eq (readBit a b) (readBit c b)) : Eq a c :=
  have pack (x : F4) : Eq (digit (readBit x .false) (readBit x .true)) x :=
    F4.rec rfl rfl rfl rfl x
  (pack a).symm.trans ((Eq.map₂ digit (h .false) (h .true)).trans (pack c))

/-- The local label on its own pair. -/
theorem coord (i : Axis) (x : F4) : Eq ((isolated i x).get i) x := Axis.rec rfl rfl rfl i

/-- No label on other pairs. -/
theorem away (i j : Axis) (n : Not (Eq i j)) (x : F4) :
    Eq ((isolated i x).get j) .zero :=
  Axis.rec (motive := fun i => ∀ j, Not (Eq i j) → Eq ((isolated i x).get j) .zero)
    (Axis.rec (fun p => False.elim (p rfl)) (fun _ => rfl) (fun _ => rfl))
    (Axis.rec (fun _ => rfl) (fun p => False.elim (p rfl)) (fun _ => rfl))
    (Axis.rec (fun _ => rfl) (fun _ => rfl) (fun p => False.elim (p rfl))) i j n

/-- Empty pair. -/
theorem empty (i : Axis) : Eq (isolated i .zero) .zero := Axis.rec rfl rfl rfl i

/-- Every coordinate of the empty graph is empty. -/
theorem zeroCoord (i : Axis) : Eq (Point.zero.get i) .zero := Point.get_const _ _

/-- Decide whether two pair indices agree. -/
theorem axisSplit (i j : Axis) : Or (Eq i j) (Not (Eq i j)) :=
  let tag := Axis.rec (motive := fun _ => F4) .one .two .three
  have diff {a b : Axis} (e : Eq ((tag a).beq (tag b)) .false) : Not (Eq a b) :=
    fun p => Bool.false_ne_true (e.symm.trans ((F4.beq_eq_true_iff _ _).mpr (congrArg tag p)))
  Axis.rec (motive := fun i => ∀ j, Or (Eq i j) (Not (Eq i j)))
    (Axis.rec (.inl rfl) (.inr (diff rfl)) (.inr (diff rfl)))
    (Axis.rec (.inr (diff rfl)) (.inl rfl) (.inr (diff rfl)))
    (Axis.rec (.inr (diff rfl)) (.inr (diff rfl)) (.inl rfl)) i j

/-- Binary graph operation. -/
abbrev Law := Point → Point → Point

/-- A live singleton detects its membership bit in the other argument. -/
def Detect (f : Law) : Prop :=
  ∀ a x y, Eq (f a x) (f a y) → ∀ i b, Not (Eq (f a (edge i b)) .zero) →
    Eq (readBit (x.get i) b) (readBit (y.get i) b)

/-- Opposite law. -/
def rev (f : Law) : Law := fun x y => f y x

/-- The axioms in opposite-pair coordinates. -/
structure Tests (f : Law) : Prop where
  assoc : ∀ x y z, Eq (f (f x y) z) (f x (f y z))
  left : ∀ x, Eq (f .zero x) .zero
  right : ∀ x, Eq (f x .zero) .zero
  detect : Detect f
  detect' : Detect (rev f)
  live : ∀ i b c, Not (Eq (f (edge i b) (edge i c)) .zero)
  silent : ∀ i j, Not (Eq i j) → ∀ b c, Eq (f (edge i b) (edge j c)) .zero

variable {f : Law}

/-- The two arguments play symmetric roles. -/
theorem Tests.flip (h : Tests f) : Tests (rev f) :=
  ⟨fun x y z => (h.assoc z y x).symm, h.right, h.left, h.detect', h.detect,
    fun i b c => h.live i c b, fun i j n b c => h.silent j i (fun e => n e.symm) c b⟩

/-- Cancellation against a singleton recovers the whole tested pair. -/
theorem Tests.cancel (h : Tests f) (i : Axis) (b : Bool) {x y}
    (e : Eq (f (edge i b) x) (f (edge i b) y)) : Eq (x.get i) (y.get i) :=
  bits _ _ (fun c => h.detect _ _ _ e i c (h.live i b c))

/-- A singleton can produce output only on its own pair. -/
theorem Tests.support (h : Tests f) (i : Axis) (b : Bool) (x : Point) :
    Eq (f (edge i b) x) (isolated i ((f (edge i b) x).get i)) :=
  let y := f (edge i b) x
  Point.ext (fun j => (axisSplit i j).elim
    (fun e => Eq.subst (motive := fun j => Eq (y.get j) ((isolated i (y.get i)).get j))
      e (coord _ _).symm)
    (fun n =>
      have p := (h.assoc (edge j .false) (edge i b) x).symm.trans
        ((congrArg (fun z => f z x) (h.silent j i (fun e => n e.symm) .false b)).trans
          ((h.left x).trans (h.right _).symm))
      (h.cancel j .false p).trans ((zeroCoord j).trans (away _ _ n _).symm)))

/-- Check a predicate on the three nonzero entries of a row fixing zero. -/
theorem rowCheck (p : F4 → F4 → F4 → Bool)
    (h : Eq (F4.all (fun a => F4.all (fun b => F4.all (p a b)))) .true) (a b c : F4) :
    Eq (p a b c) .true :=
  (F4.all_eq_true_iff _).mp ((F4.all_eq_true_iff _).mp ((F4.all_eq_true_iff _).mp h a) b) c

/-- Boolean collision test for a row with entries 0, a, b, c. -/
def collision (a b c : F4) : Bool :=
  (a.beq .zero).or ((b.beq .zero).or ((c.beq .zero).or
    ((a.beq b).or ((a.beq c).or (b.beq c)))))

/-- Injectivity excludes every collision. -/
theorem noCollision (g : F4 → F4) (z : Eq (g .zero) .zero)
    (inj : ∀ x y, Eq (g x) (g y) → Eq x y) :
    Not (Eq (collision (g .one) (g .two) (g .three)) .true) :=
  have diff {x y : F4} (d : Eq (x.beq y) .false) (p : Eq (g x) (g y)) :=
    Bool.false_ne_true (d.symm.trans ((F4.beq_eq_true_iff _ _).mpr (inj _ _ p)))
  fun h => (Bool.or_eq_true_iff.mp h).elim
    (fun e => diff rfl (((F4.beq_eq_true_iff _ _).mp e).trans z.symm))
    (fun h => (Bool.or_eq_true_iff.mp h).elim
      (fun e => diff rfl (((F4.beq_eq_true_iff _ _).mp e).trans z.symm))
      (fun h => (Bool.or_eq_true_iff.mp h).elim
        (fun e => diff rfl (((F4.beq_eq_true_iff _ _).mp e).trans z.symm))
        (fun h => (Bool.or_eq_true_iff.mp h).elim
          (fun e => diff rfl ((F4.beq_eq_true_iff _ _).mp e))
          (fun h => (Bool.or_eq_true_iff.mp h).elim
            (fun e => diff rfl ((F4.beq_eq_true_iff _ _).mp e))
            (fun e => diff rfl ((F4.beq_eq_true_iff _ _).mp e))))))

open FiniteCount

/-- An injective row exhausts the block. -/
theorem onto (g : F4 → F4) (inj : ∀ x y, Eq (g x) (g y) → Eq x y) (y : F4) :
    Exists fun x => Eq (g x) y :=
  let ⟨x, _, e⟩ := HasCount.onto_of_injective eqEquivalence g (fun _ _ => True.intro)
    (fun _ _ _ _ => congrArg g) (fun a b _ _ => inj a b) (fun _ _ _ _ => True.intro)
    F4.hasCard F4.hasCard (b := y) True.intro
  ⟨x, e.symm⟩

/-- A singleton reads only its own pair. -/
theorem Tests.restrict (h : Tests f) (i : Axis) (b : Bool) (x : Point) :
    Eq (f (edge i b) x) (f (edge i b) (isolated i (x.get i))) :=
  let g := fun a => (f (edge i b) (isolated i a)).get i
  have lift (a) : Eq (f (edge i b) (isolated i a)) (isolated i (g a)) := h.support _ _ _
  have inj (a c) (e : Eq (g a) (g c)) : Eq a c :=
    have u := h.cancel i b ((lift a).trans ((congrArg (isolated i) e).trans (lift c).symm))
    (coord i a).symm.trans (u.trans (coord _ _))
  let ⟨a, p⟩ := onto g inj ((f (edge i b) x).get i)
  have eq := (lift a).trans ((congrArg (isolated i) p).trans (h.support i b x).symm)
  eq.symm.trans (congrArg (fun v => f (edge i b) (isolated i v))
    ((coord i a).symm.trans (h.cancel i b eq)))

/-- The local multiplication table. -/
def table (f : Law) (i : Axis) (a b : F4) := (f (isolated i a) (isolated i b)).get i

/-- Associativity lets singleton probes on both sides isolate the local table. -/
theorem Tests.blocks (h : Tests f) (i : Axis) (x y : Point) :
    Eq ((f x y).get i) (table f i (x.get i) (y.get i)) :=
  let a := edge i .false
  have test (u v) : Eq (f (f a (f u v)) a) (f (f a u) (f v a)) :=
    (congrArg (fun t => f t a) (h.assoc a u v).symm).trans (h.assoc _ _ _)
  have eq := h.flip.cancel i .false ((test x y).trans
    ((Eq.map₂ f (h.restrict i .false x) (h.flip.restrict i .false y)).trans (test _ _).symm))
  h.cancel i .false ((h.support _ _ _).trans
    ((congrArg (isolated i) eq).trans (h.support _ _ _).symm))

end Omega.ClosedWord.Feedback

/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.RootIsolation.RealFactorization
public import OmegaMath.Computability.EffectiveFunction.PolynomialGcd
public import OmegaMath.Computability.IntervalMachine.EffectiveRoots

/-!
Omega original.

The isolation of real roots on codes. The list of the isolating intervals of a nonzero polynomial
with rational coefficients, the root in each interval, its multiplicity and the list of the values
of all real roots at a given level, each repeated by its multiplicity, are computable from the
coefficients, for every class of functions closed under recursion. In particular these algorithms
are primitive recursive. The subdivision into parts runs on a list of open tasks, and a power of two
bounds the number of its steps.
-/

noncomputable section

@[expose] public section

namespace Omega

open Computability
open Computability.Coding (nat ratio interval)

/-- The operations of the finite ratios are computable on codes. -/
theorem effective_rationalRing {C : (Nat → Nat) → Prop} (h : RecursionClosed C) :
    rationalRing.Effective C ratio :=
  have i := h.identity (ratio.prod ratio)
  ⟨⟨h.ratioAdd (h.fst i) (h.snd i), h.ratioMul (h.fst i) (h.snd i)⟩,
    h.ratioNeg (h.identity ratio)⟩

/-- The field operations of the finite ratios are computable on codes. -/
theorem effective_rationalField {C : (Nat → Nat) → Prop} (h : RecursionClosed C) :
    rationalField.Effective C ratio :=
  ⟨effective_rationalRing h, h.ratioInv (h.identity ratio)⟩

namespace RatioPolynomial

open FiniteRatio (zero one)

/-- The test of a ratio for zero and its lowest terms are computable on codes. -/
theorem effective_fieldTest {C : (Nat → Nat) → Prop} (h : RecursionClosed C) :
    fieldTest.Effective C ratio :=
  ⟨h.ratioIsZero (h.identity ratio), h.ratioReduce (h.identity ratio)⟩

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C) {X : Type u} {Y : Type v}
variable {c : Coding X} {d : Coding Y}
include h

/-! ### Choices -/

section

variable {x : X → FiniteRatio} (hx : Computable C c ratio x) {a b : X → Y}
variable (ha : Computable C c d a) (hb : Computable C c d b)
include hx ha hb

/-- The choice between computable values by the test for zero is computable. -/
theorem computable_ifZero : Computable C c d (fun z => ifZero (x z) (a z) (b z)) :=
  have i := h.identity (c.prod nat)
  have j := h.identity ((c.prod nat).prod nat)
  have first := h.compose ha (h.fst i)
  have second := h.compose hb (h.fst i)
  have third := h.compose hb (h.fst (h.fst j))
  h.intCases (f := fun q => Nat.rec (motive := fun _ => Y) (a q.fst) (fun _ _ => b q.fst) q.snd)
    (g := fun q => b q.fst) (h.natCases (s := fun q => b q.fst.fst) first third (h.snd i))
    second (h.num hx)

/-- The choice between computable values by the test for positivity is computable. -/
theorem computable_ifPos : Computable C c d (fun z => ifPos (x z) (a z) (b z)) :=
  have i := h.identity (c.prod nat)
  have j := h.identity ((c.prod nat).prod nat)
  have second := h.compose hb (h.fst i)
  have third := h.compose ha (h.fst (h.fst j))
  h.intCases (f := fun q => Nat.rec (motive := fun _ => Y) (b q.fst) (fun _ _ => a q.fst) q.snd)
    (g := fun q => b q.fst) (h.natCases (s := fun q => a q.fst.fst) second third (h.snd i))
    second (h.num hx)

end

/-- The choice between computable values by the position of a computable interval is computable. -/
theorem computable_ifAvoids {I : X → RatioInterval} (hI : Computable C c interval I) {a b : X → Y}
    (ha : Computable C c d a) (hb : Computable C c d b) :
    Computable C c d (fun z => ifAvoids (I z) (a z) (b z)) :=
  computable_ifPos h (h.lower hI) ha (computable_ifPos h (h.ratioNeg (h.upper hI)) ha hb)

/-! ### Bounds -/

section

variable {p : X → List FiniteRatio} (hp : Computable C c ratio.list p)
include hp

/-- The leading coefficient of a computable polynomial is computable. -/
theorem computable_leading : Computable C c ratio (fun z => leading (p z)) :=
  have i := h.identity (c.prod (ratio.prod (ratio.list.prod ratio)))
  have rest := h.snd (h.snd (h.snd i))
  h.listRec (s := fun q => ifZero q.snd.snd.snd q.snd.fst q.snd.snd.snd) (h.constant c ratio zero)
    (computable_ifZero h rest (h.fst (h.snd i)) rest) hp

/-- Cauchy's bound of the roots of a computable polynomial is computable. -/
theorem computable_rootBound : Computable C c ratio (fun z => rootBound (p z)) :=
  have i := h.identity (c.prod (ratio.prod (ratio.list.prod ratio)))
  have last := computable_leading h (h.fst (h.snd (h.snd i)))
  have quotient := h.ratioMul (h.ratioAbs (h.fst (h.snd i))) (h.ratioInv (h.ratioAbs last))
  have term := h.ratioAdd (h.constant (c.prod (ratio.prod (ratio.list.prod ratio))) ratio one)
    quotient
  have greater := h.ratioMax (h.snd (h.snd (h.snd i))) term
  h.listRec (s := fun q : Prod X (Prod FiniteRatio (Prod (List FiniteRatio) FiniteRatio)) =>
      FiniteRatio.max q.snd.snd.snd
      (one.add (q.snd.fst.abs.mul (leading q.snd.snd.fst).abs.inv)))
    (h.constant c ratio zero) greater hp

/-- The polynomial of the absolute values of the coefficients is computable. -/
theorem computable_absolute : Computable C c ratio.list (fun z => absolute (p z)) :=
  have i := h.identity (c.prod (ratio.prod (ratio.list.prod ratio.list)))
  have longer := h.cons (h.ratioAbs (h.fst (h.snd i))) (h.snd (h.snd (h.snd i)))
  h.listRec (s := fun q : Prod X (Prod FiniteRatio (Prod (List FiniteRatio) (List FiniteRatio))) =>
      List.cons q.snd.fst.abs q.snd.snd.snd)
    (h.constant c ratio.list List.nil) longer hp

/-- The derivative of a computable polynomial is computable. -/
theorem computable_derivative : Computable C c ratio.list (fun z => derivative (p z)) :=
  CoeffList.computable_hasse h (effective_rationalRing h).semiring (h.constant c nat Nat.one) hp

end

/-! ### Subdivision -/

/-- One step of the subdivision: take the first open task `(k, a, w)`, which asks for the parts of
`[a, a + w]` after at most `k` further halvings. Either put `a` before the points found so far, or
open the tasks for the right half and then for the left half. -/
def openTask (q : List FiniteRatio)
    (s : Prod (List (Prod Nat (Prod FiniteRatio FiniteRatio))) (List FiniteRatio)) :
    Prod (List (Prod Nat (Prod FiniteRatio FiniteRatio))) (List FiniteRatio) :=
  List.rec (motive := fun _ =>
      Prod (List (Prod Nat (Prod FiniteRatio FiniteRatio))) (List FiniteRatio)) s
    (fun t rest _ =>
      let a := t.snd.fst
      let w := t.snd.snd
      let done := Prod.mk rest (List.cons a s.snd)
      Nat.rec (motive := fun _ =>
          Prod (List (Prod Nat (Prod FiniteRatio FiniteRatio))) (List FiniteRatio)) done
        (fun k _ => ifAvoids (horner q ⟨a, a.add w⟩) done
          (ifAvoids (horner (derivative q) ⟨a, a.add w⟩) done
            (Prod.mk (List.cons (Prod.mk k (Prod.mk (a.add w.half).reduce w.half))
              (List.cons (Prod.mk k (Prod.mk a w.half)) rest)) s.snd))) t.fst) s.fst

/-- Several steps of the subdivision. -/
def openTasks (q : List FiniteRatio) (n : Nat)
    (s : Prod (List (Prod Nat (Prod FiniteRatio FiniteRatio))) (List FiniteRatio)) :
    Prod (List (Prod Nat (Prod FiniteRatio FiniteRatio))) (List FiniteRatio) :=
  Nat.rec (motive := fun _ =>
    Prod (List (Prod Nat (Prod FiniteRatio FiniteRatio))) (List FiniteRatio)) s
    (fun _ s => openTask q s) n

omit h in
private theorem openTasks_add (q : List FiniteRatio) (m n : Nat)
    (s : Prod (List (Prod Nat (Prod FiniteRatio FiniteRatio))) (List FiniteRatio)) :
    Eq (openTasks q (m.add n) s) (openTasks q n (openTasks q m s)) :=
  Nat.rec (motive := fun n => Eq (openTasks q (m.add n) s) (openTasks q n (openTasks q m s))) rfl
    (fun _ ih => congrArg (openTask q) ih) n

omit h in
private theorem openTasks_nil (q : List FiniteRatio) (n : Nat) (out : List FiniteRatio) :
    Eq (openTasks q n (Prod.mk List.nil out)) (Prod.mk List.nil out) :=
  Nat.rec (motive := fun n => Eq (openTasks q n (Prod.mk List.nil out)) (Prod.mk List.nil out)) rfl
    (fun _ ih => congrArg (openTask q) ih) n

omit h in
private theorem ifPos_or (x : FiniteRatio) :
    Or (∀ {A : Type} (a b : A), Eq (ifPos x a b) a) (∀ {A : Type} (a b : A), Eq (ifPos x a b) b) :=
  have split : ∀ (z : Int) (d : Nat), Or (∀ {A : Type} (a b : A), Eq (ifPos ⟨z, d⟩ a b) a)
      (∀ {A : Type} (a b : A), Eq (ifPos ⟨z, d⟩ a b) b) := fun z d =>
    Int.rec (motive := fun z => Or (∀ {A : Type} (a b : A), Eq (ifPos ⟨z, d⟩ a b) a)
        (∀ {A : Type} (a b : A), Eq (ifPos ⟨z, d⟩ a b) b))
      (fun n => Nat.rec (motive := fun n => Or
          (∀ {A : Type} (a b : A), Eq (ifPos ⟨Int.ofNat n, d⟩ a b) a)
          (∀ {A : Type} (a b : A), Eq (ifPos ⟨Int.ofNat n, d⟩ a b) b))
        (Or.inr (fun _ _ => rfl)) (fun _ _ => Or.inl (fun _ _ => rfl)) n)
      (fun _ => Or.inr (fun _ _ => rfl)) z
  split x.num x.denPred

omit h in
private theorem ifAvoids_or (I : RatioInterval) :
    Or (∀ {A : Type} (a b : A), Eq (ifAvoids I a b) a)
      (∀ {A : Type} (a b : A), Eq (ifAvoids I a b) b) :=
  (ifPos_or I.lower).elim (fun e => Or.inl (fun a b => e a (ifPos I.upper.neg a b)))
    (fun e => (ifPos_or I.upper.neg).elim
      (fun g => Or.inl (fun a b => (e a (ifPos I.upper.neg a b)).trans (g a b)))
      (fun g => Or.inr (fun a b => (e a (ifPos I.upper.neg a b)).trans (g a b))))

omit h in
/-- Fewer than `2 ^ (n + 1)` steps close a task with at most `n` halvings, and they put the points
of the subdivision before the points found so far. -/
theorem exists_openTasks (q : List FiniteRatio) (n : Nat) : ∀ (a w : FiniteRatio)
    (rest : List (Prod Nat (Prod FiniteRatio FiniteRatio))) (out : List FiniteRatio),
    Exists (fun j => And (Nat.lt j (Nat.zero.succ.succ.pow n.succ))
      (Eq (openTasks q j (Prod.mk (List.cons (Prod.mk n (Prod.mk a w)) rest) out))
        (Prod.mk rest (mesh q n a w out)))) :=
  Nat.rec (motive := fun n => ∀ (a w : FiniteRatio)
      (rest : List (Prod Nat (Prod FiniteRatio FiniteRatio))) (out : List FiniteRatio),
      Exists (fun j => And (Nat.lt j (Nat.zero.succ.succ.pow n.succ))
        (Eq (openTasks q j (Prod.mk (List.cons (Prod.mk n (Prod.mk a w)) rest) out))
          (Prod.mk rest (mesh q n a w out)))))
    (fun _ _ _ _ => ⟨Nat.zero.succ, Nat.le_refl _, rfl⟩)
    (fun n ih a w rest out =>
      let P : Nat := Nat.zero.succ.succ.pow n.succ
      let I := horner q ⟨a, a.add w⟩
      let J := horner (derivative q) ⟨a, a.add w⟩
      let done := Prod.mk rest (List.cons a out)
      let right := (a.add w.half).reduce
      let start := Prod.mk (List.cons (Prod.mk n.succ (Prod.mk a w)) rest) out
      let more := Prod.mk (List.cons (Prod.mk n (Prod.mk right w.half))
        (List.cons (Prod.mk n (Prod.mk a w.half)) rest)) out
      let finer := mesh q n a w.half (mesh q n right w.half out)
      have double : Eq (P.mul Nat.zero.succ.succ) (P.add P) := Nat.mul_two P
      have positive : Nat.lt Nat.zero P := Nat.pow_pos (Nat.zero_lt_succ _)
      have small : Nat.lt Nat.zero.succ (Nat.zero.succ.succ.pow n.succ.succ) :=
        Eq.subst (motive := Nat.lt Nat.zero.succ) double.symm (Nat.add_le_add positive positive)
      have first : Eq (openTasks q Nat.zero.succ start) (ifAvoids I done (ifAvoids J done more)) :=
        rfl
      (ifAvoids_or I).elim
        (fun e => ⟨Nat.zero.succ, small, first.trans ((e _ _).trans
          (congrArg (Prod.mk rest) (e _ _).symm))⟩)
        (fun e => (ifAvoids_or J).elim
          (fun g => ⟨Nat.zero.succ, small, first.trans ((e _ _).trans ((g _ _).trans
            (congrArg (Prod.mk rest) ((e _ _).trans (g _ _)).symm)))⟩)
          (fun g => (ih right w.half (List.cons (Prod.mk n (Prod.mk a w.half)) rest) out).elim
            (fun i hi => (ih a w.half rest (mesh q n right w.half out)).elim (fun j hj =>
              have total : Eq (openTasks q (Nat.zero.succ.add (i.add j)) start)
                  (Prod.mk rest finer) :=
                (openTasks_add q Nat.zero.succ (i.add j) start).trans
                  ((congrArg (openTasks q (i.add j)) (first.trans ((e _ _).trans (g _ _)))).trans
                    ((openTasks_add q i j more).trans
                      ((congrArg (openTasks q j) hi.right).trans hj.right)))
              have bound : Nat.lt (Nat.zero.succ.add (i.add j)) (P.add P) :=
                have shape : Eq (Nat.zero.succ.add (i.add j)).succ (i.succ.add j.succ) :=
                  (congrArg Nat.succ ((Nat.succ_add Nat.zero (i.add j)).trans
                    (congrArg Nat.succ (Nat.zero_add (i.add j))))).trans
                    (congrArg Nat.succ (Nat.succ_add i j).symm)
                Eq.subst (motive := fun t => Nat.le t (P.add P)) shape.symm
                  (Nat.add_le_add hi.left hj.left)
              ⟨Nat.zero.succ.add (i.add j), Eq.subst (motive := Nat.lt (Nat.zero.succ.add
                (i.add j))) double.symm bound, total.trans (congrArg (Prod.mk rest)
                  ((e _ _).trans (g _ _)).symm)⟩))))) n

/-- One step of the subdivision of a computable state is computable. -/
theorem computable_openTask {q : X → List FiniteRatio} (hq : Computable C c ratio.list q)
    {s : X → Prod (List (Prod Nat (Prod FiniteRatio FiniteRatio))) (List FiniteRatio)}
    (hs : Computable C c ((nat.prod (ratio.prod ratio)).list.prod ratio.list) s) :
    Computable C c ((nat.prod (ratio.prod ratio)).list.prod ratio.list)
      (fun x => openTask (q x) (s x)) :=
  let T := nat.prod (ratio.prod ratio)
  have i := h.identity (c.prod (T.prod T.list))
  have j := h.identity ((c.prod (T.prod T.list)).prod nat)
  have task := h.fst (h.snd i)
  have a := h.fst (h.snd task)
  have rest := h.snd (h.snd i)
  have out := h.snd (h.compose hs (h.fst i))
  have done := h.prodMk rest (h.cons a out)
  have a' := h.compose a (h.fst j)
  have w' := h.compose (h.snd (h.snd task)) (h.fst j)
  have done' := h.compose done (h.fst j)
  have q' := h.compose hq (h.fst (h.fst j))
  have part := h.intervalMk a' (h.ratioAdd a' w')
  have I := IntervalMachine.computable_horner h q' part
  have J := IntervalMachine.computable_horner h (computable_derivative h q') part
  have half := h.ratioHalf w'
  have right := h.ratioReduce (h.ratioAdd a' half)
  have two := h.cons (h.prodMk (h.snd j) (h.prodMk right half))
    (h.cons (h.prodMk (h.snd j) (h.prodMk a' half)) (h.compose rest (h.fst j)))
  have more := h.prodMk two (h.compose out (h.fst j))
  have step := computable_ifAvoids h I done' (computable_ifAvoids h J done' more)
  have cases_ := h.natCases done step (h.fst task)
  (h.listCases hs cases_ (h.fst hs)).congr (fun _ => rfl)

/-- The points of the subdivision of a computable interval are computable. -/
theorem computable_mesh {q : X → List FiniteRatio} (hq : Computable C c ratio.list q)
    {n : X → Nat} (hn : Computable C c nat n) {a w : X → FiniteRatio}
    (ha : Computable C c ratio a) (hw : Computable C c ratio w) {rest : X → List FiniteRatio}
    (hr : Computable C c ratio.list rest) :
    Computable C c ratio.list (fun x => mesh (q x) (n x) (a x) (w x) (rest x)) :=
  let T := nat.prod (ratio.prod ratio)
  let start : X → Prod (List (Prod Nat (Prod FiniteRatio FiniteRatio))) (List FiniteRatio) :=
    fun x => Prod.mk (List.cons (Prod.mk (n x) (Prod.mk (a x) (w x))) List.nil) (rest x)
  let N : X → Nat := fun x => Nat.zero.succ.succ.pow (n x).succ
  have i := h.identity (c.prod (nat.prod (T.list.prod ratio.list)))
  have hstart : Computable C c (T.list.prod ratio.list) start :=
    h.prodMk (h.cons (h.prodMk hn (h.prodMk ha hw)) (h.constant c T.list List.nil)) hr
  have step := computable_openTask h (h.compose hq (h.fst i)) (h.snd (h.snd i))
  have run : Computable C c (T.list.prod ratio.list) (fun x => openTasks (q x) (N x) (start x)) :=
    h.natRec (s := fun z => openTask (q z.fst) z.snd.snd) hstart step
      (h.natPow (h.constant c nat Nat.zero.succ.succ) (h.natSucc hn))
  (h.snd run).congr (fun x => (exists_openTasks (q x) (n x) (a x) (w x) List.nil (rest x)).elim
    (fun j hj =>
      have count : Eq (N x) (j.add ((N x).sub j)) :=
        (Nat.add_sub_of_le (Nat.le_of_lt hj.left)).symm
      congrArg (fun p : Prod (List (Prod Nat (Prod FiniteRatio FiniteRatio)))
          (List FiniteRatio) => p.snd)
        ((congrArg (fun k => openTasks (q x) k (start x)) count).trans
          ((openTasks_add (q x) j ((N x).sub j) (start x)).trans
            ((congrArg (openTasks (q x) ((N x).sub j)) hj.right).trans
              (openTasks_nil (q x) _ _))))))

/-! ### The sweep and the list of intervals -/

/-- The intervals with a change of sign between neighbours in a computable list of points are
computable, for a computable function. -/
theorem computable_sweep {f : X → FiniteRatio → FiniteRatio}
    (hf : Computable C (c.prod ratio) ratio (fun z => f z.fst z.snd)) {rest : X → List FiniteRatio}
    (hr : Computable C c ratio.list rest) {a : X → FiniteRatio} (ha : Computable C c ratio a) :
    Computable C c interval.list (fun x => sweep (f x) (rest x) (a x)) :=
  have i := h.identity (c.prod (ratio.prod ratio))
  have j := h.identity (c.prod (ratio.prod (ratio.list.prod (ratio.prod interval.list))))
  have atNext := h.compose hf (h.prodMk (h.fst i) (h.fst (h.snd i)))
  have next := computable_ifZero h atNext (h.snd (h.snd i)) (h.fst (h.snd i))
  have b := h.fst (h.snd j)
  have s := h.fst (h.snd (h.snd (h.snd j)))
  have y := h.snd (h.snd (h.snd (h.snd j)))
  have fb := h.compose hf (h.prodMk (h.fst j) b)
  have fs := h.compose hf (h.prodMk (h.fst j) s)
  have step := computable_ifZero h fb y (computable_ifPos h (h.ratioNeg (h.ratioMul fs fb))
    (h.cons (h.intervalMk s b) y) y)
  have zeroCase : ∀ (x : FiniteRatio) {s b : FiniteRatio} (V : FiniteRatio → List RatioInterval)
      (G : List RatioInterval → List RatioInterval),
      Eq (ifZero x (V (ifZero x s b)) (G (V (ifZero x s b)))) (ifZero x (V s) (G (V b))) :=
    fun x s b V G =>
    have split : ∀ (z : Int) (d : Nat), Eq
        (ifZero ⟨z, d⟩ (V (ifZero ⟨z, d⟩ s b)) (G (V (ifZero ⟨z, d⟩ s b))))
        (ifZero ⟨z, d⟩ (V s) (G (V b))) := fun z d =>
      Int.rec (motive := fun z => Eq
          (ifZero ⟨z, d⟩ (V (ifZero ⟨z, d⟩ s b)) (G (V (ifZero ⟨z, d⟩ s b))))
          (ifZero ⟨z, d⟩ (V s) (G (V b))))
        (fun n => Nat.rec (motive := fun n => Eq
            (ifZero ⟨Int.ofNat n, d⟩ (V (ifZero ⟨Int.ofNat n, d⟩ s b))
              (G (V (ifZero ⟨Int.ofNat n, d⟩ s b))))
            (ifZero ⟨Int.ofNat n, d⟩ (V s) (G (V b)))) rfl (fun _ _ => rfl) n) (fun _ => rfl) z
    split x.num x.denPred
  h.listDescend (V := fun x m s => sweep (f x) m s) (σ := ratio) (base := fun _ => List.nil)
    next (h.constant (c.prod ratio) interval.list List.nil) step (fun _ _ => rfl)
    (fun x b m s => zeroCase (f x b) (fun t => sweep (f x) m t)
      (fun y => ifPos ((f x s).mul (f x b)).neg (List.cons ⟨s, b⟩ y) y)) hr ha

/-- The intervals with a change of sign between neighbours in the whole list are computable. -/
theorem computable_sweepAll {f : X → FiniteRatio → FiniteRatio}
    (hf : Computable C (c.prod ratio) ratio (fun z => f z.fst z.snd)) {L : X → List FiniteRatio}
    (hL : Computable C c ratio.list L) :
    Computable C c interval.list (fun x => sweepAll (f x) (L x)) :=
  have i := h.identity (c.prod (ratio.prod ratio.list))
  have j := h.identity ((c.prod (ratio.prod ratio.list)).prod ratio)
  have f' := h.compose hf (h.prodMk (h.fst (h.fst j)) (h.snd j))
  have step := computable_sweep h (f := fun z => f z.fst) f' (h.snd (h.snd i)) (h.fst (h.snd i))
  h.listCases (s := fun z => sweep (f z.fst) z.snd.snd z.snd.fst)
    (h.constant c interval.list List.nil) step hL

section

variable {q : X → List FiniteRatio} (hq : Computable C c ratio.list q)
variable {s : ∀ x, Separation (q x)} (hl : Computable C c ratio.list (fun x => (s x).left))
variable (hr : Computable C c ratio.list (fun x => (s x).right))
include hq hl hr

/-- The fineness that separates the zeros of a computable polynomial from those of its derivative is
computable from the two factors of a computable combination to one. -/
theorem computable_fineness {B : X → FiniteRatio} (hB : Computable C c ratio B) :
    Computable C c ratio (fun x => (s x).fineness (B x)) :=
  have K := h.intervalMk (h.ratioNeg hB) hB
  have slopes := h.ratioAdd (IntervalMachine.computable_slopeBound h hq K)
    (IntervalMachine.computable_slopeBound h (computable_derivative h hq) K)
  have factors := h.ratioAdd
    (IntervalMachine.computable_value h (computable_absolute h hl) hB)
    (IntervalMachine.computable_value h (computable_absolute h hr) hB)
  have unit := h.constant c ratio one
  (h.ratioMul (h.ratioAdd slopes unit) (h.ratioAdd factors unit)).congr (fun _ => rfl)

/-- The number of halvings is computable. -/
theorem computable_depth : Computable C c nat (fun x => (s x).depth) :=
  have B := computable_rootBound h hq
  h.ceilLog2 (h.ratioMul (h.ratioAdd B B) (computable_fineness h hq hl hr B))

/-- **The isolation of the real roots is computable** for a computable polynomial with a computable
combination of it and its derivative to one. -/
theorem computable_isolate : Computable C c interval.list (fun x => isolate (q x) (s x)) :=
  have B := computable_rootBound h hq
  have points := computable_mesh h hq (computable_depth h hq hl hr) (h.ratioNeg B)
    (h.ratioAdd B B) (h.cons B (h.constant c ratio.list List.nil))
  have i := h.identity (c.prod ratio)
  have values := IntervalMachine.computable_value h (h.compose hq (h.fst i)) (h.snd i)
  computable_sweepAll h (f := fun x => value (q x)) values points

end

/-! ### The roots and their multiplicities -/

/-- A computable list with a computable entry repeated a computable number of times before it is
computable. -/
theorem computable_repeated {Y : Type} {d : Coding Y} {b : X → Y}
    (hb : Computable C c d b) {n : X → Nat} (hn : Computable C c nat n) {L : X → List Y}
    (hL : Computable C c d.list L) :
    Computable C c d.list (fun x => CoeffList.repeated (b x) (n x) (L x)) :=
  have i := h.identity (c.prod (nat.prod d.list))
  have longer := h.cons (h.compose hb (h.fst i)) (h.snd (h.snd i))
  h.natRec (s := fun q => List.cons (b q.fst) q.snd.snd) hL longer hn

variable {p : X → List FiniteRatio} (hp : Computable C c ratio.list p)
include hp

/-- The separable part of a computable polynomial is computable. -/
theorem computable_separablePart : Computable C c ratio.list (fun x => separablePart (p x)) :=
  FieldPolynomial.computable_separablePart h (effective_rationalField h) (effective_fieldTest h) hp

/-- **The list of the isolating intervals of all real roots is computable** from the coefficients of
a nonzero polynomial. -/
theorem computable_realRoots (ne : ∀ x, Not (CoeffList.Same ratios (p x) List.nil)) :
    Computable C c interval.list (fun x => realRoots (p x) (ne x)) :=
  have q := computable_separablePart h hp
  have result := FieldPolynomial.computable_extendedGcd h (effective_rationalField h)
    (effective_fieldTest h) q (computable_derivative h q)
  computable_isolate h (s := fun x => separation (p x) (ne x)) q
    (FieldPolynomial.computable_left h result) (FieldPolynomial.computable_right h result)

variable {I : X → RatioInterval} (hI : Computable C c interval I)
include hI

/-- The interval of a computable level for the root in a computable interval is computable. -/
theorem computable_realRoot {k : X → Nat} (hk : Computable C c nat k) :
    Computable C c interval (fun x => realRoot (p x) (I x) (k x)) :=
  have i := h.identity (c.prod ratio)
  have q := h.compose (computable_separablePart h hp) (h.fst i)
  have J := h.compose hI (h.fst i)
  have y := IntervalMachine.computable_value h q (h.snd i)
  have side := h.bySign (h.ratioNeg y) y
    (h.num (IntervalMachine.computable_value h q (h.lower J)))
  IntervalMachine.computable_bisect h
    (f := fun x => orient (value (separablePart (p x))) (I x)) side hI
    (h.natAdd hk (h.ceilLog2 (h.width hI)))

/-- The multiplicity of the root in a computable interval is computable. -/
theorem computable_multiplicity : Computable C c nat (fun x => multiplicity (p x) (I x)) :=
  have i := h.identity (c.prod (ratio.list.prod (ratio.list.list.prod (nat.prod nat))))
  have j := h.identity (c.prod (ratio.list.prod nat))
  have q := h.fst (h.snd i)
  have J := h.compose hI (h.fst i)
  have change := h.ratioNeg (h.ratioMul (IntervalMachine.computable_value h q (h.lower J))
    (IntervalMachine.computable_value h q (h.upper J)))
  have step := computable_ifPos h change (h.fst (h.snd (h.snd (h.snd i))))
    (h.snd (h.snd (h.snd (h.snd i))))
  h.listDescend (V := fun x L n => firstChange L (I x) n) (σ := nat)
    (base := fun _ => Nat.zero) (h.natSucc (h.snd (h.snd j)))
    (h.constant (c.prod nat) nat Nat.zero) step (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (FieldPolynomial.computable_separableParts h (effective_rationalField h)
      (effective_fieldTest h) hp) (h.constant c nat Nat.zero.succ)

omit hI

/-- The intervals of a level of the roots in a list of intervals, each repeated by its
multiplicity. -/
def rootValues (p : List FiniteRatio) (k : Nat) (L : List RatioInterval) : List RatioInterval :=
  List.rec (motive := fun _ => List RatioInterval) List.nil
    (fun I _ rest => CoeffList.repeated (realRoot p I k) (multiplicity p I) rest) L

omit h hp in
/-- Reading the repeated roots at a level gives the repeated intervals of this level. -/
theorem map_repeatedRoots (p : List FiniteRatio) (hp : Not (CoeffList.Same ratios p List.nil))
    (k : Nat) : Eq (List.map (fun y : RatioInterval.Sequence.RealNumber => y.val k)
      (repeatedRoots p hp)) (rootValues p k (realRoots p hp)) :=
  have repeated_ : ∀ (y : RatioInterval.Sequence.RealNumber) (m : Nat)
      (L : List RatioInterval.Sequence.RealNumber),
      Eq (List.map (fun y : RatioInterval.Sequence.RealNumber => y.val k)
        (CoeffList.repeated y m L)) (CoeffList.repeated (y.val k) m
          (List.map (fun y : RatioInterval.Sequence.RealNumber => y.val k) L)) := fun y m L =>
    Nat.rec (motive := fun m => Eq
      (List.map (fun y : RatioInterval.Sequence.RealNumber => y.val k) (CoeffList.repeated y m L))
      (CoeffList.repeated (y.val k) m
        (List.map (fun y : RatioInterval.Sequence.RealNumber => y.val k) L))) rfl
      (fun _ ih => congrArg (List.cons (y.val k)) ih) m
  have along : ∀ (L : List RatioInterval)
      (g : ∀ I, List.Mem I L → RatioInterval.Sequence.IsDyadic (realRoot p I)),
      Eq (List.map (fun y : RatioInterval.Sequence.RealNumber => y.val k)
        (CoeffList.withMultiplicity (rootPairs p L g))) (rootValues p k L) := fun L =>
    List.rec (motive := fun L =>
        ∀ g : (∀ I, List.Mem I L → RatioInterval.Sequence.IsDyadic (realRoot p I)),
          Eq (List.map (fun y : RatioInterval.Sequence.RealNumber => y.val k)
            (CoeffList.withMultiplicity (rootPairs p L g))) (rootValues p k L)) (fun _ => rfl)
      (fun I L ih g => (repeated_ ⟨realRoot p I, g I (List.Mem.head L)⟩ (multiplicity p I) _).trans
        (congrArg (CoeffList.repeated (realRoot p I k) (multiplicity p I))
          (ih (fun J m => g J (List.Mem.tail I m))))) L
  along (realRoots p hp) _

/-- **The list of all real roots at a level is computable**: the intervals of the level `k` of the
real roots of a nonzero polynomial, in increasing order and each repeated by its multiplicity, are
computable from the coefficients and `k`. -/
theorem computable_repeatedRoots (ne : ∀ x, Not (CoeffList.Same ratios (p x) List.nil))
    {k : X → Nat} (hk : Computable C c nat k) : Computable C c interval.list (fun x =>
      List.map (fun y : RatioInterval.Sequence.RealNumber => y.val (k x))
        (repeatedRoots (p x) (ne x))) :=
  have i := h.identity (c.prod (interval.prod (interval.list.prod interval.list)))
  have p' := h.compose hp (h.fst i)
  have root := computable_realRoot h p' (h.fst (h.snd i)) (h.compose hk (h.fst i))
  have step := computable_repeated h root (computable_multiplicity h p' (h.fst (h.snd i)))
    (h.snd (h.snd (h.snd i)))
  have values : Computable C c interval.list (fun x => rootValues (p x) (k x)
      (realRoots (p x) (ne x))) :=
    h.listRec (s := fun q => CoeffList.repeated (realRoot (p q.fst) q.snd.fst (k q.fst))
      (multiplicity (p q.fst) q.snd.fst) q.snd.snd.snd) (h.constant c interval.list List.nil) step
      (computable_realRoots h hp ne)
  values.congr (fun x => (map_repeatedRoots (p x) (ne x) (k x)).symm)

end RatioPolynomial

end Omega

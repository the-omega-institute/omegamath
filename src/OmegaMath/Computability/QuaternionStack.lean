/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Computability.QuaternionFractran
public import OmegaMath.Harmonic.HurwitzFreeGroup

/-!
Omega original.

The six norm-five quaternions as a last-in first-out stack. A word is pushed by
right multiplication. The gate built from the conjugate of a letter and the
denominator five fires on a reduced word exactly when that letter is the last
one, and then it removes that letter.
-/

noncomputable section

@[expose] public section

namespace Omega.Computability.QuaternionStack

open Omega.Geometry.BargmannGram (Quad4)
open Omega.Hurwitz (Generator Residue)
open Omega.Hurwitz.FreeGroup
open Omega.Computability.QuaternionFractran (Step Enabled)

/-- The quaternion gate state with the same four coordinates. -/
def state (q : Quaternion) : Quad4 := ⟨q.w, q.x, q.y, q.z⟩

/-- The state reached by multiplying the letters of a word from left to right. -/
def stack (w : Word) : Quad4 := state (evalQuat w)

/-- Append a letter at the end of a word. -/
def snoc (w : Word) (g : Generator) : Word :=
  Word.rec (Word.cons g .nil) (fun h _ rest => Word.cons h rest) w

/-- The right factor that pushes a letter. -/
def push (g : Generator) : Quad4 := state (generatorQuat g)

/-- The right factor that pops a letter, the conjugate of the pushing factor. -/
def pop (g : Generator) : Quad4 := (push g).conj

private theorem state_injective {p q : Quaternion} (h : Eq (state p) (state q)) : Eq p q :=
  Quaternion.ext (congrArg Quad4.w h) (congrArg Quad4.x h) (congrArg Quad4.y h)
    (congrArg Quad4.z h)

/-- Appending a letter multiplies the value of the word on the right. -/
theorem evalQuat_snoc (w : Word) (g : Generator) :
    Eq (evalQuat (snoc w g)) ((evalQuat w).mul (generatorQuat g)) :=
  let a := generatorQuat g
  Word.rec (motive := fun w => Eq (evalQuat (snoc w g)) ((evalQuat w).mul a))
    ((Quaternion.mul_scalar Int.one a).trans (Quaternion.scalar_mul Int.one a).symm)
    (fun h tail ih => (congrArg (generatorQuat h).mul ih).trans
      (Quaternion.mul_assoc (generatorQuat h) (evalQuat tail) a).symm) w

private theorem generator_mul_conj (g : Generator) :
    Eq ((generatorQuat g).mul (generatorQuat g).conj) (Quaternion.scalar (Int.ofNat five)) :=
  (Quaternion.mul_conj_eq_normSq (generatorQuat g)).trans
    (congrArg (fun n => Quaternion.scalar (Int.ofNat n)) (generator_normSq g))

private theorem eval_snoc_pop (w : Word) (g : Generator) :
    Eq ((evalQuat (snoc w g)).mul (generatorQuat g).conj)
      (Quaternion.scale (Int.ofNat five) (evalQuat w)) :=
  let a := generatorQuat g
  (congrArg (fun q : Quaternion => q.mul a.conj) (evalQuat_snoc w g)).trans
    ((Quaternion.mul_assoc (evalQuat w) a a.conj).trans
      ((congrArg (evalQuat w).mul (generator_mul_conj g)).trans
        (Quaternion.mul_scalar (Int.ofNat five) (evalQuat w))))

/-- The gate with denominator one pushes a letter on any word. -/
theorem push_step (w : Word) (g : Generator) :
    Step (stack w) (push g) Nat.one (stack (snoc w g)) :=
  And.intro (Nat.succ_ne_zero Nat.zero)
    ((congrArg state (evalQuat_snoc w g)).symm.trans
      (congrArg state (Quaternion.scale_one (evalQuat (snoc w g))).symm))

/-- The conjugate gate with denominator five pops the last letter of any word. -/
theorem pop_step (w : Word) (g : Generator) :
    Step (stack (snoc w g)) (pop g) five (stack w) :=
  And.intro (Nat.succ_ne_zero _) (congrArg state (eval_snoc_pop w g))

private theorem opposite_opposite (g : Generator) : Eq g.opposite.opposite g :=
  Generator.rec rfl rfl rfl rfl rfl rfl g

private theorem conj_eq_opposite (g : Generator) :
    Eq (generatorQuat g).conj (generatorQuat g.opposite) :=
  Generator.rec rfl rfl rfl rfl rfl rfl g

private theorem follows (g h : Generator) : Or (Eq g h.opposite) (Eq (g.isOpposite h) .false) :=
  let check := fun (g h : Generator) => Or (Eq g h.opposite) (Eq (g.isOpposite h) .false)
  (Generator.rec (motive := fun g => ∀ h, check g h)
    (Generator.rec (motive := check .iPos)
      (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl))
    (Generator.rec (motive := check .iNeg)
      (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl))
    (Generator.rec (motive := check .jPos)
      (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl))
    (Generator.rec (motive := check .jNeg)
      (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl))
    (Generator.rec (motive := check .kPos)
      (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl))
    (Generator.rec (motive := check .kNeg)
      (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl))
    g) h

private theorem snoc_reduced_or (w : Word) (h : Generator) : IsReduced w →
    Or (Exists fun rest => Eq w (snoc rest h.opposite)) (IsReduced (snoc w h)) :=
  let goal := fun w : Word =>
    Or (Exists fun rest => Eq w (snoc rest h.opposite)) (IsReduced (snoc w h))
  Word.rec (motive := fun w => IsReduced w → goal w)
    (fun _ => Or.inr (And.intro True.intro True.intro))
    (fun k tail ih hr => (ih hr.right).elim
      (fun e => e.elim fun rest same =>
        Or.inl (Exists.intro (Word.cons k rest) (congrArg (Word.cons k) same)))
      (fun reduced => (Word.rec (motive := fun tail =>
          tail.AllowsPrepend k → IsReduced (snoc tail h) → goal (Word.cons k tail))
        (fun _ reduced => (follows k h).elim
          (fun same => Or.inl (Exists.intro .nil (congrArg (fun g => Word.cons g .nil) same)))
          (fun allowed => Or.inr (And.intro allowed reduced)))
        (fun _ _ _ allowed reduced => Or.inr (And.intro allowed reduced)) tail)
        hr.left reduced)) w

/-- On a reduced word, a pop gate fires exactly when its letter is the last letter,
and the output is the product of the word without that letter. -/
theorem pop_step_iff (w : Word) (hr : IsReduced w) (g : Generator) (q : Quad4) :
    Iff (Step (stack w) (pop g) five q)
      (Exists fun rest => And (Eq w (snoc rest g)) (Eq q (stack rest))) :=
  Iff.intro
    (fun step => (snoc_reduced_or w g.opposite hr).elim
      (fun e => e.elim fun rest same =>
        have ends : Eq w (snoc rest g) :=
          same.trans (congrArg (snoc rest) (opposite_opposite g))
        have fired : Step (stack w) (pop g) five (stack rest) :=
          Eq.subst (motive := fun v => Step (stack v) (pop g) five (stack rest)) ends.symm
            (pop_step rest g)
        Exists.intro rest (And.intro ends (step.deterministic fired)))
      (fun reduced =>
        have value : Eq (stack (snoc w g.opposite)) (Quad4.scale (Int.ofNat five) q) :=
          (congrArg state ((evalQuat_snoc w g.opposite).trans
            (congrArg (evalQuat w).mul (conj_eq_opposite g).symm))).trans step.right
        False.elim (reduced_word_not_div_five (snoc w g.opposite) reduced
          (Exists.intro q.w (Exists.intro q.x (Exists.intro q.y (Exists.intro q.z
            (And.intro (congrArg Quad4.w value) (And.intro (congrArg Quad4.x value)
              (And.intro (congrArg Quad4.y value) (congrArg Quad4.z value)))))))))))
    (fun h => h.elim fun rest e =>
      Eq.subst (motive := fun v => Step (stack v) (pop g) five q) e.left.symm
        (Eq.subst (motive := Step (stack (snoc rest g)) (pop g) five) e.right.symm
          (pop_step rest g)))

/-- On a reduced word, a pop gate is enabled exactly when its letter is the last letter. -/
theorem pop_enabled_iff (w : Word) (hr : IsReduced w) (g : Generator) :
    Iff (Enabled (stack w) (pop g) five) (Exists fun rest => Eq w (snoc rest g)) :=
  Iff.intro
    (fun h => h.elim fun q step => ((pop_step_iff w hr g q).mp step).elim fun rest e =>
      Exists.intro rest e.left)
    (fun h => h.elim fun rest e => Exists.intro (stack rest)
      ((pop_step_iff w hr g (stack rest)).mpr (Exists.intro rest (And.intro e rfl))))

private theorem cons_ne_nil (g : Generator) (tail : Word) : Not (Eq (Word.cons g tail) .nil) :=
  fun h => Eq.subst (motive := Word.rec (motive := fun _ => Prop) False (fun _ _ _ => True))
    h True.intro

theorem snoc_ne_nil (w : Word) (g : Generator) : Not (Eq (snoc w g) .nil) :=
  Word.rec (motive := fun w => Not (Eq (snoc w g) .nil))
    (cons_ne_nil g .nil) (fun h tail _ => cons_ne_nil h (snoc tail g)) w

/-- A nonempty word has a last letter. -/
theorem exists_last (w : Word) (hn : Not (Eq w .nil)) :
    Exists fun rest => Exists fun g => Eq w (snoc rest g) :=
  let goal := fun w : Word => Exists fun rest => Exists fun g => Eq w (snoc rest g)
  (Word.rec (motive := fun w => Or (Eq w .nil) (goal w)) (Or.inl rfl)
    (fun k _ ih => Or.inr (ih.elim
      (fun e => Exists.intro .nil (Exists.intro k (congrArg (Word.cons k) e)))
      (fun h => h.elim fun rest h => h.elim fun g e =>
        Exists.intro (Word.cons k rest) (Exists.intro g (congrArg (Word.cons k) e))))) w).elim
    (fun e => False.elim (hn e)) (fun h => h)

private def headOr (g : Generator) : Word → Generator := Word.rec g (fun h _ _ => h)
private def tailOf : Word → Word := Word.rec .nil (fun _ tail _ => tail)

/-- The last letter and the word before it are determined by the word. -/
theorem snoc_injective {v w : Word} {g h : Generator} (e : Eq (snoc v g) (snoc w h)) :
    And (Eq v w) (Eq g h) :=
  let claim := fun v w : Word => Eq (snoc v g) (snoc w h) → And (Eq v w) (Eq g h)
  (Word.rec (motive := fun v => ∀ w, claim v w)
    (Word.rec (motive := claim .nil)
      (fun e => And.intro rfl (congrArg (headOr g) e))
      (fun _ w _ e => False.elim (snoc_ne_nil w h (congrArg tailOf e).symm)))
    (fun k v ih => Word.rec (motive := claim (Word.cons k v))
      (fun e => False.elim (snoc_ne_nil v g (congrArg tailOf e)))
      (fun _ w _ e =>
        have rest := ih w (congrArg tailOf e)
        And.intro (Eq.map₂ Word.cons (congrArg (headOr k) e) rest.left) rest.right)) v) w e

/-- On a nonempty reduced word exactly one of the six pop gates is enabled. -/
theorem unique_pop (w : Word) (hr : IsReduced w) (hn : Not (Eq w .nil)) :
    Exists fun g => And (Enabled (stack w) (pop g) five)
      (∀ h, Enabled (stack w) (pop h) five → Eq h g) :=
  (exists_last w hn).elim fun rest e => e.elim fun g ends =>
    Exists.intro g (And.intro
      ((pop_enabled_iff w hr g).mpr (Exists.intro rest ends))
      (fun h enabled => ((pop_enabled_iff w hr h).mp enabled).elim fun _ other =>
        (snoc_injective (other.symm.trans ends)).right))

/-- No pop gate is enabled on the empty word. -/
theorem empty_blocks_pop (g : Generator) : Not (Enabled (stack .nil) (pop g) five) :=
  fun h => ((pop_enabled_iff .nil True.intro g).mp h).elim fun rest e =>
    snoc_ne_nil rest g e.symm

private def cancelledI : Word := Word.cons .iPos (Word.cons .iNeg .nil)
private def cancelledJ : Word := Word.cons .jPos (Word.cons .jNeg .nil)

private theorem cancelled_same : Eq (stack cancelledI) (stack cancelledJ) :=
  let e := fun g : Generator =>
    ((congrArg (fun q => (generatorQuat g).mul q)
      ((Quaternion.mul_scalar Int.one (generatorQuat g.opposite)).trans
        ((Quaternion.scale_one (generatorQuat g.opposite)).trans (conj_eq_opposite g).symm))).trans
      (generator_mul_conj g))
  congrArg state ((e .iPos).trans (e .jPos).symm)

/-- Reducedness cannot be dropped. Two different words with a cancelling pair have the
same product, so a pop gate can fire on a word whose last letter is another one. -/
theorem unreduced_pop_fails :
    Exists fun v => Exists fun w => And (Not (Eq v w)) (And (Eq (stack v) (stack w))
      (Exists fun g => And (Enabled (stack w) (pop g) five)
        (Not (Exists fun rest => Eq w (snoc rest g))))) :=
  let isI : Generator → Prop := Generator.rec True True False False False False
  let last : Word := Word.cons .iPos .nil
  Exists.intro cancelledI (Exists.intro cancelledJ (And.intro
    (fun e => Eq.subst (motive := isI) (congrArg (headOr .iPos) e) True.intro)
    (And.intro cancelled_same (Exists.intro .iNeg (And.intro
      (Exists.intro (stack last) (Eq.subst (motive := fun s => Step s (pop .iNeg) five (stack last))
        cancelled_same (pop_step last .iNeg)))
      (fun h => h.elim fun _ e =>
        have same := (snoc_injective (v := Word.cons .jPos .nil) (g := .jNeg) e).right
        Eq.subst (motive := isI) same.symm True.intro))))))

end Omega.Computability.QuaternionStack

/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Adjugate
public import OmegaMath.Algebra.Field.Basic
public import OmegaMath.Algebra.Semiring.Polynomial.Degree

/-!
Omega original.

Elimination of unknowns over a field with a Boolean test for zero. A list of linear equations is
solved by a computed vector. If there are at most as many equations as unknowns and the determinant
of the coefficients vanishes, this vector is not zero.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open RangeMatrix (identity)
open Polynomial (Expr Variables)

/-! ### Lists all of whose members have a property -/

/-- Every member of the list has the property. -/
def Every {B : Type} (P : B → Prop) (l : List B) : Prop :=
  List.rec (motive := fun _ => Prop) True (fun b _ rest => And (P b) rest) l

/-- A property of all members may be weakened. -/
theorem Every.mono {B : Type} {P Q : B → Prop} (h : ∀ b, P b → Q b) {l : List B} :
    Every P l → Every Q l :=
  List.rec (motive := fun l => Every P l → Every Q l) (fun _ => True.intro)
    (fun b _ ih p => ⟨h b p.left, ih p.right⟩) l

/-- A property of the values at the members of a list. -/
theorem Every.of_each {B C : Type} {P : C → Prop} (f : B → C) {l : List B} :
    Every P (each f l) → Every (fun b => P (f b)) l :=
  List.rec (motive := fun l => Every P (each f l) → Every (fun b => P (f b)) l)
    (fun _ => True.intro) (fun _ _ ih p => ⟨p.left, ih p.right⟩) l

/-- A property of all listed rows holds for every index of the range. -/
theorem Every.at_row {B : Type} {P : B → Prop} (n a : Nat) (m : Nat → B)
    (h : Every P (rowsFrom n a m)) (i : Nat) (lower : Nat.le a i) (upper : Nat.lt i (a.add n)) :
    P (m i) :=
  Nat.rec (motive := fun n => ∀ a, Every P (rowsFrom n a m) → Nat.le a i → Nat.lt i (a.add n) →
      P (m i))
    (fun _ _ lower upper => False.elim (Nat.lt_irrefl i (Nat.le_trans upper lower)))
    (fun _ ih a h lower upper => (Nat.eq_or_lt_of_le lower).elim
      (fun e => Eq.subst (motive := fun t => P (m t)) e h.left)
      (fun l => ih a.succ h.right l
          (Nat.lt_of_lt_of_eq upper (Nat.succ_add _ _).symm))) n a h lower upper

variable {A : Type} {relation : A → A → Prop} (f : FieldOps A relation)
variable (t : f.ring.toCommSemiringOps.ZeroTest)

private def x (i : Nat) : Expr := .var i

/-- The row `w` minus the multiple of the row `p` that clears the column `c`. -/
def clearRow (c : Nat) (p w : Nat → A) (j : Nat) : A :=
  t.reduce (f.ring.add (w j) (f.ring.mul (f.ring.neg (f.ring.mul (w c) (f.inv (p c)))) (p j)))

/-- A chosen row and the other rows, with one more row `v` among the others. -/
def keepRow {B : Type} (v : B) (o : Option (Prod B (List B))) : Option (Prod B (List B)) :=
  Option.rec (motive := fun _ => Option (Prod B (List B))) .none
    (fun s => .some ⟨s.fst, .cons v s.snd⟩) o

/-- The first listed row with a nonzero entry in the column `c`, together with the other rows, if
there is such a row. -/
def splitPivot (c : Nat) (l : List (Nat → A)) : Option (Prod (Nat → A) (List (Nat → A))) :=
  List.rec (motive := fun _ => Option (Prod (Nat → A) (List (Nat → A)))) .none
    (fun v l next => Bool.rec (motive := fun _ => Option (Prod (Nat → A) (List (Nat → A))))
      (.some ⟨v, l⟩) (keepRow v next) (t.isZero (v c))) l

/-- A solution of the linear equations with the listed rows of coefficients in the `n` unknowns
`c, …, c+n-1`, found by elimination. -/
def solution (n c : Nat) (l : List (Nat → A)) : Nat → A :=
  Nat.rec (motive := fun _ => Nat → List (Nat → A) → Nat → A) (fun _ _ _ => f.ring.zero)
    (fun n next c l => Option.rec (motive := fun _ => Nat → A) (identity f.ring c)
      (fun s =>
        let z := next c.succ (each (clearRow f t c s.fst) s.snd)
        replaceRow c (f.ring.neg (f.ring.mul (f.inv (s.fst c))
          (sumFrom f.ring n c.succ (fun j => f.ring.mul (s.fst j) (z j))))) z)
      (splitPivot f t c l)) n c l

/-- The properties of a pivot row with a nonzero entry in the column `c` and of the other rows. -/
structure IsPivot (c : Nat) (l : List (Nat → A)) (s : Prod (Nat → A) (List (Nat → A))) :
    Prop where
  ne_zero : Not (f.ring.eqv (s.fst c) f.ring.zero)
  rows : ∀ Q : (Nat → A) → Prop, Q s.fst → Every Q s.snd → Every Q l
  length : Eq l.length s.snd.length.succ
  expand : ∀ g : List (Nat → A) → A, Form f.ring g →
    let d := f.ring.mul (s.fst c) (g (each (clearRow f t c s.fst) s.snd))
    Or (f.ring.eqv (expand f.ring c g l) d) (f.ring.eqv (expand f.ring c g l) (f.ring.neg d))

variable {f} (law : f.Laws)
include law

private theorem clearRow_eqv (c : Nat) (p w : Nat → A) (j : Nat) :
    f.ring.eqv (clearRow f t c p w j) (combination f.ring f.ring.one w
      (f.ring.neg (f.ring.mul (w c) (f.inv (p c)))) p j) :=
  law.ring.trans (t.reduce_eqv _)
    (law.ring.add_congr (law.ring.symm (law.ring.one_mul _)) (law.ring.refl _))

private theorem clearRow_column (c : Nat) (p w : Nat → A)
    (pivot : Not (f.ring.eqv (p c) f.ring.zero)) :
    f.ring.eqv (clearRow f t c p w c) f.ring.zero :=
  let l := law.ring
  let vars : Variables A := .cons (w c) (.cons (p c) (.cons (f.inv (p c)) (.nil f.ring)))
  l.trans (t.reduce_eqv _) (l.trans (Polynomial.prove f.ring l vars
      ((x 0).add (((x 0).mul (x 2)).neg.mul (x 1))) ((x 0).sub ((x 0).mul ((x 1).mul (x 2)))) rfl)
    (l.trans (l.sub_congr (l.refl _) (l.trans (l.mul_congr (l.refl _) (law.mul_inv pivot))
      (l.mul_one _))) (l.add_neg _)))

/-- A form that vanishes whenever the row `p` occurs does not change when multiples of `p` are
added to the listed rows. -/
private theorem clear_rows (c : Nat) (p : Nat → A) (l : List (Nat → A))
    {g : List (Nat → A) → A} (h : Form f.ring g) (kills : Kills f.ring p g) :
    f.ring.eqv (g (each (clearRow f t c p) l)) (g l) :=
  let r := f.ring
  let lr := law.ring
  List.rec (motive := fun l => ∀ g : List (Nat → A) → A, Form r g → Kills r p g →
      r.eqv (g (each (clearRow f t c p) l)) (g l)) (fun _ _ _ => lr.refl _)
    (fun w l ih g h kills =>
      let rest := each (clearRow f t c p) l
      let b := r.neg (r.mul (w c) (f.inv (p c)))
      lr.trans (h.congr .nil _ (combination r r.one w b p) rest (clearRow_eqv t law c p w))
        (lr.trans (h.linear .nil r.one w b p rest)
          (lr.trans (lr.add_congr (lr.refl _) (lr.mul_congr (lr.refl _) (kills .nil rest)))
            (lr.trans (Polynomial.prove r lr (.cons (g (.cons w rest)) (.cons b (.nil r)))
                (((Expr.one).mul (x 0)).add ((x 1).mul .zero)) (x 0) rfl)
              (ih _ (h.cons r w) (fun q => kills (.cons w q))))))) l g h kills

private theorem expand_cleared (c : Nat) (e : (Nat → A) → Nat → A) (l : List (Nat → A))
    (zero : ∀ w, f.ring.eqv (e w c) f.ring.zero) (g : List (Nat → A) → A) :
    f.ring.eqv (expand f.ring c g (each e l)) f.ring.zero :=
  let lr := law.ring
  List.rec (motive := fun l => ∀ g : List (Nat → A) → A,
      f.ring.eqv (expand f.ring c g (each e l)) f.ring.zero) (fun _ => lr.refl _)
    (fun w l ih g => lr.trans (lr.sub_congr (lr.mul_congr (zero w) (lr.refl _)) (ih _))
      (Polynomial.prove f.ring lr (.cons (g (each e l)) (.nil f.ring))
        ((Expr.zero.mul (x 0)).sub .zero) .zero rfl)) l g

private theorem isPivot_head (c : Nat) (v : Nat → A) (l : List (Nat → A))
    (pivot : Not (f.ring.eqv (v c) f.ring.zero)) : IsPivot f t c (.cons v l) ⟨v, l⟩ :=
  let r := f.ring
  let lr := law.ring
  ⟨pivot, fun _ head rest => ⟨head, rest⟩, rfl, fun g h => Or.inl
    (have form := h.expand r lr c
     lr.trans (lr.symm (clear_rows t law c v l (form.cons r v) (form.kills r lr v)))
      (lr.trans (lr.sub_congr (lr.refl _) (expand_cleared law c (clearRow f t c v) l
          (fun w => clearRow_column t law c v w pivot) (fun k => g (.cons v k))))
        (Polynomial.prove r lr (.cons (r.mul (v c) (g (each (clearRow f t c v) l))) (.nil r))
          ((x 0).sub .zero) (x 0) rfl)))⟩

private theorem isPivot_tail (c : Nat) (v : Nat → A) (l : List (Nat → A))
    (zero : f.ring.eqv (v c) f.ring.zero) {s : Prod (Nat → A) (List (Nat → A))}
    (h : IsPivot f t c l s) : IsPivot f t c (.cons v l) ⟨s.fst, .cons v s.snd⟩ :=
  let r := f.ring
  let lr := law.ring
  let p := s.fst
  let rest := each (clearRow f t c p) s.snd
  ⟨h.ne_zero, fun Q head rest => ⟨rest.left, h.rows Q head rest.right⟩,
    congrArg Nat.succ h.length, fun g form =>
      let d := r.mul (p c) (g (.cons v rest))
      let d' := r.mul (p c) (g (.cons (clearRow f t c p v) rest))
      let E := expand r c (fun k => g (.cons v k)) l
      have same : r.eqv d d' := lr.mul_congr (lr.refl _) (form.congr .nil v _ rest (fun j =>
        lr.symm (lr.trans (t.reduce_eqv _) (lr.trans (lr.add_congr (lr.refl _) (lr.mul_congr
            (lr.neg_congr (lr.mul_congr zero (lr.refl _))) (lr.refl _)))
          (Polynomial.prove r lr (.cons (v j) (.cons (f.inv (p c)) (.cons (p j) (.nil r))))
            ((x 0).add ((Expr.zero.mul (x 1)).neg.mul (x 2))) (x 0) rfl)))))
      have drop : r.eqv (expand r c g (.cons v l)) (r.neg E) :=
        lr.trans (lr.sub_congr (lr.mul_congr zero (lr.refl _)) (lr.refl E))
          (Polynomial.prove r lr (.cons (g l) (.cons E (.nil r)))
            ((Expr.zero.mul (x 0)).sub (x 1)) (x 1).neg rfl)
      (h.expand (fun k => g (.cons v k)) (form.cons r v)).elim
        (fun e => Or.inr (lr.trans drop (lr.neg_congr (lr.trans e same))))
        (fun e => Or.inl (lr.trans drop (lr.trans (lr.neg_congr e)
          (lr.trans (lr.neg_neg _) same))))⟩

/-- Either the whole column is zero, or a pivot row is found. -/
theorem splitPivot_spec (c : Nat) (l : List (Nat → A)) :
    Option.rec (motive := fun _ => Prop)
      (Every (fun v => f.ring.eqv (v c) f.ring.zero) l) (IsPivot f t c l) (splitPivot f t c l) :=
  let Spec := fun (l : List (Nat → A)) (o : Option (Prod (Nat → A) (List (Nat → A)))) =>
    Option.rec (motive := fun _ => Prop) (Every (fun v => f.ring.eqv (v c) f.ring.zero) l)
      (IsPivot f t c l) o
  List.rec (motive := fun l => Spec l (splitPivot f t c l)) True.intro
    (fun v l ih => Bool.rec (motive := fun b => Eq (t.isZero (v c)) b → Spec (.cons v l)
        (Bool.rec (motive := fun _ => Option (Prod (Nat → A) (List (Nat → A)))) (.some ⟨v, l⟩)
          (keepRow v (splitPivot f t c l)) b))
      (fun e => isPivot_head t law c v l
        (fun z => Bool.ne_true_of_eq_false e ((t.isZero_iff (v c)).mpr z)))
      (fun e =>
        have zero : f.ring.eqv (v c) f.ring.zero := (t.isZero_iff (v c)).mp e
        Option.rec (motive := fun o => Spec l o → Spec (.cons v l) (keepRow v o))
          (fun h => ⟨zero, h⟩) (fun _ h => isPivot_tail t law c v l zero h)
          (splitPivot f t c l) ih) (t.isZero (v c)) rfl) l

end Omega.Determinant

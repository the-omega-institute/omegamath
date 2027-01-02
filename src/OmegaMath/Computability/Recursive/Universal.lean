/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.Recursive.Program

/-!
Omega original.

The function that evaluates all programs for primitive recursive functions is total recursive. A
list of questions "value of program `e` at `x`" is answered from its end to its beginning, each one
from the answers found before. The table of answers is a primitive recursive function of the list,
all its entries are right, and every question is answered by some list, which a search finds. As the
evaluation is not primitive recursive, not every total recursive function is primitive recursive.
-/

noncomputable section

@[expose] public section

namespace Omega.Computability

open Omega Pairing
open Coding (nat)

namespace Program

/-! ### Tables of answers -/

/-- The first answer to the question `q` in a table. A table is a list of pairs of a question and
its answer, and a question is the number of the pair of a program and an argument. -/
def lookup (q : Nat) (T : List (Prod Nat Nat)) : Option Nat :=
  List.rec (motive := fun _ => Option Nat) Option.none (fun entry _ found =>
    Bool.rec (motive := fun _ => Option Nat) found (Option.some entry.snd)
      (Arithmetic.natEq entry.fst q)) T

/-- A value is used if it is known. -/
def whenKnown (o : Option Nat) (f : Nat → Option Nat) : Option Nat :=
  Option.rec (motive := fun _ => Option Nat) Option.none f o

/-- The answer to the question about the program with the tag `t` and the parts `a`, `b` at `x`, if
it follows from the table `T`. The number of the program itself is `e`. -/
def answerParts (T : List (Prod Nat Nat)) (e a b t x : Nat) : Option Nat :=
  byTag (Option.some x.succ) (Option.some (left x)) (Option.some (right x))
    (whenKnown (lookup (pair a x) T) (fun u =>
      whenKnown (lookup (pair b x) T) (fun v => Option.some (pair u v))))
    (whenKnown (lookup (pair b x) T) (fun u => lookup (pair a u) T))
    (Nat.rec (motive := fun _ => Option Nat) (lookup (pair a (left x)) T)
      (fun k _ => whenKnown (lookup (pair e (pair (left x) k)) T)
        (fun y => lookup (pair b (pair (left x) (pair k y))) T)) (right x)) t

/-- The answer to a question, if it follows from the table `T`. -/
def answer (q : Nat) (T : List (Prod Nat Nat)) : Option Nat :=
  Nat.rec (motive := fun _ => Option Nat) (Option.some Nat.zero)
    (fun m _ => answerParts T (left q) (left (right m)) (right (right m)) (left m) (right q))
    (left q)

/-- The table for a list of questions: the questions are treated from the end of the list to its
beginning, and a question enters the table when its answer follows from the later ones. -/
def table (w : List Nat) : List (Prod Nat Nat) :=
  List.rec (motive := fun _ => List (Prod Nat Nat)) List.nil (fun q _ T =>
    Option.rec (motive := fun _ => List (Prod Nat Nat)) T
      (fun y => List.cons (Prod.mk q y) T) (answer q T)) w

/-! ### The answers are right -/

/-- All answers that can be read from the table are values. -/
def Sound (T : List (Prod Nat Nat)) : Prop :=
  ∀ e x y, Eq (lookup (pair e x) T) (Option.some y) → Eq y (value e x)

private theorem absurd_none {y : Nat} {P : Prop} (h : Eq Option.none (Option.some y)) : P :=
  False.elim (Eq.subst (motive := fun o : Option Nat =>
    Option.rec (motive := fun _ => Prop) True (fun _ => False) o) h True.intro)

private theorem of_whenKnown {o : Option Nat} {f : Nat → Option Nat} {y : Nat}
    (h : Eq (whenKnown o f) (Option.some y)) :
    Exists (fun u => And (Eq o (Option.some u)) (Eq (f u) (Option.some y))) :=
  Option.rec (motive := fun o => Eq (whenKnown o f) (Option.some y) →
      Exists (fun u => And (Eq o (Option.some u)) (Eq (f u) (Option.some y))))
    absurd_none (fun u e => Exists.intro u (And.intro rfl e)) o h

private theorem whenKnown_of {o : Option Nat} {f : Nat → Option Nat} {u : Nat}
    (h : Eq o (Option.some u)) : Eq (whenKnown o f) (f u) := congrArg (fun o => whenKnown o f) h

private theorem answerParts_sound {T : List (Prod Nat Nat)} (s : Sound T) {e a b t : Nat}
    (he : ∀ x, Eq (value e x) (combine (value a) (value b) t x)) {x y : Nat}
    (h : Eq (answerParts T e a b t x) (Option.some y)) :
    Eq y (combine (value a) (value b) t x) :=
  byTag_elim (fun t => (∀ x, Eq (value e x) (combine (value a) (value b) t x)) →
      Eq (answerParts T e a b t x) (Option.some y) → Eq y (combine (value a) (value b) t x))
    (fun _ h => (Option.some.inj h).symm) (fun _ h => (Option.some.inj h).symm)
    (fun _ h => (Option.some.inj h).symm)
    (fun _ h => (of_whenKnown h).elim (fun _ hu => (of_whenKnown hu.right).elim (fun _ hv =>
      (Option.some.inj hv.right).symm.trans
        (Eq.map₂ pair (s _ _ _ hu.left) (s _ _ _ hv.left)))))
    (fun _ h => (of_whenKnown h).elim (fun _ hu =>
      (s _ _ _ hu.right).trans (congrArg (value a) (s _ _ _ hu.left))))
    (fun _ he h =>
      let l := left x
      have step : ∀ r, (∀ k, Eq (value e (pair l k)) (Nat.rec (motive := fun _ => Nat) (value a l)
            (fun k y => value b (pair l (pair k y))) k)) →
          Eq (Nat.rec (motive := fun _ => Option Nat) (lookup (pair a l) T)
            (fun k _ => whenKnown (lookup (pair e (pair l k)) T)
              (fun y => lookup (pair b (pair l (pair k y))) T)) r) (Option.some y) →
          Eq y (Nat.rec (motive := fun _ => Nat) (value a l)
            (fun k y => value b (pair l (pair k y))) r) := fun r before =>
        Nat.rec (motive := fun r => Eq (Nat.rec (motive := fun _ => Option Nat)
            (lookup (pair a l) T) (fun k _ => whenKnown (lookup (pair e (pair l k)) T)
              (fun y => lookup (pair b (pair l (pair k y))) T)) r) (Option.some y) →
            Eq y (Nat.rec (motive := fun _ => Nat) (value a l)
              (fun k y => value b (pair l (pair k y))) r))
          (fun h => s _ _ _ h)
          (fun k _ h => (of_whenKnown h).elim (fun _ hu => (s _ _ _ hu.right).trans
            (congrArg (fun y => value b (pair l (pair k y)))
              ((s _ _ _ hu.left).trans (before k))))) r
      step (right x) (fun k => (he (pair l k)).trans (Eq.map₂ (fun m r =>
        Nat.rec (motive := fun _ => Nat) (value a m) (fun k y => value b (pair m (pair k y))) r)
        (left_pair l k) (right_pair l k))) h) t he h

private theorem answer_sound {T : List (Prod Nat Nat)} (s : Sound T) {q y : Nat}
    (h : Eq (answer q T) (Option.some y)) : Eq y (value (left q) (right q)) :=
  Nat.rec (motive := fun e => Eq (left q) e → Eq (Nat.rec (motive := fun _ => Option Nat)
      (Option.some Nat.zero) (fun m _ => answerParts T (left q) (left (right m)) (right (right m))
        (left m) (right q)) e) (Option.some y) → Eq y (value e (right q)))
    (fun _ h => (Option.some.inj h).symm)
    (fun m _ e h => (answerParts_sound s (fun x => (congrArg (fun e => value e x) e).trans
      (value_succ m x)) h).trans (value_succ m (right q)).symm) (left q) rfl h

/-- Lookup in a table with one more entry. -/
private theorem lookup_cons (q k y : Nat) (T : List (Prod Nat Nat)) :
    Or (And (Eq k q) (Eq (lookup q (List.cons (Prod.mk k y) T)) (Option.some y)))
      (And (Not (Eq k q)) (Eq (lookup q (List.cons (Prod.mk k y) T)) (lookup q T))) :=
  Arithmetic.natEq_cases k q (fun b =>
      Or (And (Eq k q) (Eq (Bool.rec (motive := fun _ => Option Nat) (lookup q T)
          (Option.some y) b) (Option.some y)))
        (And (Not (Eq k q)) (Eq (Bool.rec (motive := fun _ => Option Nat) (lookup q T)
          (Option.some y) b) (lookup q T))))
    (fun e => Or.inl (And.intro e rfl)) (fun ne => Or.inr (And.intro ne rfl))

/-- Every answer in the table of a list of questions is right. -/
theorem sound_table (w : List Nat) : Sound (table w) :=
  List.rec (motive := fun w => Sound (table w)) (fun _ _ _ h => absurd_none h)
    (fun q w ih =>
      have general : ∀ o, Eq (answer q (table w)) o → Sound (Option.rec
          (motive := fun _ => List (Prod Nat Nat)) (table w)
          (fun y => List.cons (Prod.mk q y) (table w)) o) := fun o =>
        Option.rec (motive := fun o => Eq (answer q (table w)) o → Sound (Option.rec
            (motive := fun _ => List (Prod Nat Nat)) (table w)
            (fun y => List.cons (Prod.mk q y) (table w)) o)) (fun _ => ih)
          (fun v known e x y h => (lookup_cons (pair e x) q v (table w)).elim
            (fun c => (Option.some.inj (h.symm.trans c.right)).trans
              ((answer_sound ih known).trans (Eq.map₂ value
                ((congrArg left c.left).trans (left_pair e x))
                ((congrArg right c.left).trans (right_pair e x)))))
            (fun c => ih e x y (c.right.symm.trans h))) o
      general (answer q (table w)) rfl) w

/-! ### Every question is answered -/

/-- The table of the list `w` answers the question about the program `e` at `x`. -/
def Knows (w : List Nat) (e x : Nat) : Prop :=
  Eq (lookup (pair e x) (table w)) (Option.some (value e x))

/-- The table of a longer list still answers all questions answered before. -/
private theorem knows_cons (q : Nat) {w : List Nat} {e x : Nat} (h : Knows w e x) :
    Knows (List.cons q w) e x :=
  have sound := sound_table (List.cons q w) e x
  have general : ∀ o, Eq (answer q (table w)) o → Exists (fun y =>
      Eq (lookup (pair e x) (table (List.cons q w))) (Option.some y)) := fun o =>
    Option.rec (motive := fun o => Eq (answer q (table w)) o → Exists (fun y =>
        Eq (lookup (pair e x) (table (List.cons q w))) (Option.some y)))
      (fun a => Exists.intro (value e x) ((congrArg (fun o => lookup (pair e x) (Option.rec
        (motive := fun _ => List (Prod Nat Nat)) (table w)
        (fun y => List.cons (Prod.mk q y) (table w)) o)) a).trans h))
      (fun v a =>
        have t : Eq (lookup (pair e x) (table (List.cons q w)))
            (lookup (pair e x) (List.cons (Prod.mk q v) (table w))) :=
          congrArg (fun o => lookup (pair e x) (Option.rec
            (motive := fun _ => List (Prod Nat Nat)) (table w)
            (fun y => List.cons (Prod.mk q y) (table w)) o)) a
        (lookup_cons (pair e x) q v (table w)).elim
          (fun c => Exists.intro v (t.trans c.right))
          (fun c => Exists.intro (value e x) (t.trans (c.right.trans h)))) o
  (general (answer q (table w)) rfl).elim
    (fun y hy => hy.trans (congrArg Option.some (sound y hy)))

/-- A question whose answer follows from the table of `w` is answered when it is put in front. -/
private theorem knows_of_answer {w : List Nat} {e x y : Nat}
    (h : Eq (answer (pair e x) (table w)) (Option.some y)) : Knows (List.cons (pair e x) w) e x :=
  have t : Eq (lookup (pair e x) (table (List.cons (pair e x) w))) (Option.some y) :=
    (congrArg (fun o => lookup (pair e x) (Option.rec
      (motive := fun _ => List (Prod Nat Nat)) (table w)
      (fun y => List.cons (Prod.mk (pair e x) y) (table w)) o)) h).trans
      ((lookup_cons (pair e x) (pair e x) y (table w)).elim (fun c => c.right)
        (fun c => False.elim (c.left rfl)))
  t.trans (congrArg Option.some (sound_table _ e x y t))

/-- Some list answers the question and all questions that the list `w` answers. -/
private def Reaches (w : List Nat) (e x : Nat) : Prop :=
  Exists (fun w' => And (∀ e x, Knows w e x → Knows w' e x) (Knows w' e x))

private theorem reaches_of_answer {w w' : List Nat} {e x y : Nat}
    (more : ∀ e x, Knows w e x → Knows w' e x)
    (h : Eq (answer (pair e x) (table w')) (Option.some y)) : Reaches w e x :=
  Exists.intro (List.cons (pair e x) w') (And.intro
    (fun _ _ k => knows_cons (pair e x) (more _ _ k)) (knows_of_answer h))

private theorem reaches_parts {e a b t : Nat}
    (he : ∀ x T, Eq (answer (pair e x) T) (answerParts T e a b t x))
    (ha : ∀ x w, Reaches w a x) (hb : ∀ x w, Reaches w b x) : ∀ x w, Reaches w e x :=
  byTag_elim (fun t => (∀ x T, Eq (answer (pair e x) T) (answerParts T e a b t x)) →
      ∀ x w, Reaches w e x)
    (fun he x _ => reaches_of_answer (fun _ _ k => k) (he x _))
    (fun he x _ => reaches_of_answer (fun _ _ k => k) (he x _))
    (fun he x _ => reaches_of_answer (fun _ _ k => k) (he x _))
    (fun he x w => (ha x w).elim (fun w₁ h₁ => (hb x w₁).elim (fun _ h₂ =>
      reaches_of_answer (fun _ _ k => h₂.left _ _ (h₁.left _ _ k))
        ((he x _).trans ((whenKnown_of (h₂.left _ _ h₁.right)).trans (whenKnown_of h₂.right))))))
    (fun he x w => (hb x w).elim (fun w₁ h₁ => (ha (value b x) w₁).elim (fun _ h₂ =>
      reaches_of_answer (fun _ _ k => h₂.left _ _ (h₁.left _ _ k))
        ((he x _).trans ((whenKnown_of (h₂.left _ _ h₁.right)).trans h₂.right)))))
    (fun _ he x w =>
      let l := left x
      let next : List (Prod Nat Nat) → Nat → Nat → Option Nat := fun T m r =>
        Nat.rec (motive := fun _ => Option Nat) (lookup (pair a m) T)
          (fun k _ => whenKnown (lookup (pair e (pair m k)) T)
            (fun y => lookup (pair b (pair m (pair k y))) T)) r
      have at_ : ∀ r T, Eq (answer (pair e (pair l r)) T) (next T l r) := fun r T =>
        (he (pair l r) T).trans (Eq.map₂ (next T) (left_pair l r) (right_pair l r))
      have all : ∀ r, Reaches w e (pair l r) := fun r =>
        Nat.rec (motive := fun r => Reaches w e (pair l r))
          ((ha l w).elim (fun _ h₁ => reaches_of_answer h₁.left ((at_ Nat.zero _).trans h₁.right)))
          (fun k ih => ih.elim (fun w₁ h₁ =>
            (hb (pair l (pair k (value e (pair l k)))) w₁).elim (fun _ h₂ =>
              reaches_of_answer (fun _ _ k => h₂.left _ _ (h₁.left _ _ k))
                ((at_ k.succ _).trans ((whenKnown_of (h₂.left _ _ h₁.right)).trans h₂.right))))) r
      Eq.subst (motive := Reaches w e) (pair_unpair x) (all (right x))) t he

/-- **Every question is answered by some list.** -/
theorem exists_knows (e x : Nat) : Exists (fun w => Knows w e x) :=
  have general : ∀ s e, Nat.le e s → ∀ x w, Reaches w e x := fun s =>
    have zero : ∀ x w, Reaches w Nat.zero x := fun x w =>
      reaches_of_answer (y := Nat.zero) (fun _ _ k => k)
        (congrArg (fun l => Nat.rec (motive := fun _ => Option Nat) (Option.some Nat.zero)
          (fun m _ => answerParts (table w) l (left (right m)) (right (right m)) (left m)
            (right (pair Nat.zero x))) l) (left_pair Nat.zero x))
    Nat.rec (motive := fun s => ∀ e, Nat.le e s → ∀ x w, Reaches w e x)
      (fun e le => Eq.subst (motive := fun e => ∀ x w, Reaches w e x)
        (Nat.le_antisymm le (Nat.zero_le e)).symm zero)
      (fun s ih e => Nat.rec (motive := fun e => Nat.le e s.succ → ∀ x w, Reaches w e x)
        (fun _ => zero)
        (fun m _ le =>
          have inner := components_le (right m)
          have below : ∀ {a}, Nat.le a (right m) → Nat.le a s := fun l =>
            Nat.le_trans l (Nat.le_trans (components_le m).right (Nat.le_of_succ_le_succ le))
          reaches_parts (fun x T => Eq.map₂ (fun l r =>
              Nat.rec (motive := fun _ => Option Nat) (Option.some Nat.zero)
                (fun m _ => answerParts T l (left (right m)) (right (right m)) (left m) r) l)
              (left_pair m.succ x) (right_pair m.succ x))
            (ih _ (below inner.left)) (ih _ (below inner.right))) e) s
  (general e e (Nat.le_refl e) x List.nil).elim (fun w h => Exists.intro w h.right)

/-! ### Tables on codes -/

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {Y : Type v} {c : Coding X} {d : Coding Y}
include h

/-- A choice by a computable tag among six computable values is computable. -/
theorem computable_byTag {y₀ y₁ y₂ y₃ y₄ y₅ : X → Y} (h₀ : Computable C c d y₀)
    (h₁ : Computable C c d y₁) (h₂ : Computable C c d y₂) (h₃ : Computable C c d y₃)
    (h₄ : Computable C c d y₄) (h₅ : Computable C c d y₅) {t : X → Nat}
    (ht : Computable C c nat t) :
    Computable C c d (fun x => byTag (y₀ x) (y₁ x) (y₂ x) (y₃ x) (y₄ x) (y₅ x) (t x)) :=
  have i₁ := h.identity (c.prod nat)
  have i₂ := h.identity ((c.prod nat).prod nat)
  have i₃ := h.identity (((c.prod nat).prod nat).prod nat)
  have i₄ := h.identity ((((c.prod nat).prod nat).prod nat).prod nat)
  have i₅ := h.identity (((((c.prod nat).prod nat).prod nat).prod nat).prod nat)
  have x₂ := h.fst (h.fst i₂)
  have x₃ := h.fst (h.fst (h.fst i₃))
  have x₄ := h.fst (h.fst (h.fst (h.fst i₄)))
  have x₅ := h.fst (h.fst (h.fst (h.fst (h.fst i₅))))
  h.natCases h₀ (h.natCases (h.compose h₁ (h.fst i₁)) (h.natCases (h.compose h₂ x₂)
    (h.natCases (h.compose h₃ x₃) (h.natCases (h.compose h₄ x₄) (h.compose h₅ x₅)
      (h.snd i₄)) (h.snd i₃)) (h.snd i₂)) (h.snd i₁)) ht

/-- Looking up a computable question in a computable table is computable. -/
theorem computable_lookup {q : X → Nat} {T : X → List (Prod Nat Nat)} (hq : Computable C c nat q)
    (hT : Computable C c (nat.prod nat).list T) :
    Computable C c nat.option (fun x => lookup (q x) (T x)) :=
  have i := h.identity (c.prod ((nat.prod nat).prod ((nat.prod nat).list.prod nat.option)))
  have entry := h.fst (h.snd i)
  have step := h.boolCases (h.snd (h.snd (h.snd i))) (h.some (h.snd entry))
    (h.natEq (h.fst entry) (h.compose hq (h.fst i)))
  h.listRec (h.constant c nat.option Option.none) step hT

/-- Using a computable value if it is known is computable. -/
theorem computable_whenKnown {o : X → Option Nat} {f : Prod X Nat → Option Nat}
    (ho : Computable C c nat.option o) (hf : Computable C (c.prod nat) nat.option f) :
    Computable C c nat.option (fun x => whenKnown (o x) (fun u => f (Prod.mk x u))) :=
  h.optionCases (h.constant c nat.option Option.none) hf ho

/-- The answer that follows from a computable table is computable. -/
theorem computable_answerParts {T : X → List (Prod Nat Nat)} {e a b t n : X → Nat}
    (hT : Computable C c (nat.prod nat).list T) (he : Computable C c nat e)
    (ha : Computable C c nat a) (hb : Computable C c nat b) (ht : Computable C c nat t)
    (hn : Computable C c nat n) :
    Computable C c nat.option (fun x => answerParts (T x) (e x) (a x) (b x) (t x) (n x)) :=
  have pairs : Computable C (nat.prod nat) nat (fun p => pair p.fst p.snd) :=
    Exists.intro (fun m => m) (And.intro h.id (fun _ => rfl))
  have ask : ∀ {Z : Type u} {k : Coding Z} {p y : Z → Nat} {U : Z → List (Prod Nat Nat)},
      Computable C k (nat.prod nat).list U → Computable C k nat p → Computable C k nat y →
      Computable C k nat.option (fun z => lookup (pair (p z) (y z)) (U z)) :=
    fun hU hp hy => computable_lookup h (h.compose pairs (h.prodMk hp hy)) hU
  have l : Computable C c nat (fun x => left (n x)) := h.apply h.left hn
  have r : Computable C c nat (fun x => right (n x)) := h.apply h.right hn
  have i := h.identity (c.prod nat)
  have j := h.identity ((c.prod nat).prod nat)
  have x := h.fst i
  have y := h.fst (h.fst j)
  have two : Computable C (c.prod nat) nat.option (fun p => whenKnown
      (lookup (pair (b p.fst) (n p.fst)) (T p.fst)) (fun v => Option.some (pair p.snd v))) :=
    computable_whenKnown h (ask (h.compose hT x) (h.compose hb x) (h.compose hn x))
      (h.some (h.compose pairs (h.prodMk (h.snd (h.fst j)) (h.snd j))))
  have next : Computable C (c.prod nat) nat.option (fun p => whenKnown
      (lookup (pair (e p.fst) (pair (left (n p.fst)) p.snd)) (T p.fst)) (fun v =>
        lookup (pair (b p.fst) (pair (left (n p.fst)) (pair p.snd v))) (T p.fst))) :=
    computable_whenKnown h
      (ask (h.compose hT x) (h.compose he x) (h.compose pairs (h.prodMk (h.compose l x) (h.snd i))))
      (ask (h.compose hT y) (h.compose hb y) (h.compose pairs (h.prodMk (h.compose l y)
        (h.compose pairs (h.prodMk (h.snd (h.fst j)) (h.snd j))))))
  computable_byTag h (h.some (h.natSucc hn)) (h.some l) (h.some r)
    (computable_whenKnown h (ask hT ha hn) two)
    (computable_whenKnown h (ask hT hb hn) (ask (h.compose hT x) (h.compose ha x) (h.snd i)))
    (h.natCases (ask hT ha l) next r) ht

/-- The table of a computable list of questions is computable. -/
theorem computable_table {w : X → List Nat} (hw : Computable C c nat.list w) :
    Computable C c (nat.prod nat).list (fun x => table (w x)) :=
  let k := c.prod (nat.prod (nat.list.prod (nat.prod nat).list))
  have i := h.identity k
  have j := h.identity (k.prod nat)
  have T := h.snd (h.snd (h.snd i))
  have q := h.fst (h.snd i)
  have m := h.snd j
  have inner := h.apply h.right m
  have parts := computable_answerParts h (h.compose T (h.fst j))
    (h.apply h.left (h.compose q (h.fst j))) (h.apply h.left inner) (h.apply h.right inner)
    (h.apply h.left m) (h.apply h.right (h.compose q (h.fst j)))
  have reply : Computable C k nat.option (fun p => answer p.snd.fst p.snd.snd.snd) :=
    h.natCases (h.constant k nat.option (Option.some Nat.zero)) parts (h.apply h.left q)
  h.listRec (s := fun p => Option.rec (motive := fun _ => List (Prod Nat Nat)) p.snd.snd.snd
      (fun y => List.cons (Prod.mk p.snd.fst y) p.snd.snd.snd) (answer p.snd.fst p.snd.snd.snd))
    (h.constant c (nat.prod nat).list List.nil)
    (h.optionCases T (h.cons (h.prodMk (h.compose q (h.fst j)) (h.snd j))
      (h.compose T (h.fst j))) reply) hw

end

/-! ### The evaluation is total recursive -/

/-- The number zero if the list with the given number answers the question, and one otherwise. -/
def missing (p : Prod Nat Nat) : Nat :=
  Option.rec (motive := fun _ => Nat) Nat.zero.succ (fun _ => Nat.zero)
    (lookup p.fst (table (nat.list.decode p.snd)))

private theorem of_missing {q n : Nat} (h : Eq (missing (Prod.mk q n)) Nat.zero) :
    Eq (lookup q (table (nat.list.decode n))) (Option.some (value (left q) (right q))) :=
  have general : ∀ o : Option Nat, Eq (lookup q (table (nat.list.decode n))) o →
      Eq (Option.rec (motive := fun _ => Nat) Nat.zero.succ (fun _ => Nat.zero) o) Nat.zero →
      Eq o (Option.some (value (left q) (right q))) := fun o =>
    Option.rec (motive := fun o => Eq (lookup q (table (nat.list.decode n))) o →
        Eq (Option.rec (motive := fun _ => Nat) Nat.zero.succ (fun _ => Nat.zero) o) Nat.zero →
        Eq o (Option.some (value (left q) (right q))))
      (fun _ e => False.elim (Nat.succ_ne_zero Nat.zero e))
      (fun y e _ => congrArg Option.some (sound_table (nat.list.decode n) (left q) (right q) y
        ((congrArg (fun q => lookup q (table (nat.list.decode n))) (pair_unpair q)).trans e))) o
  general _ rfl h

private theorem exists_not_missing (q : Nat) :
    Exists (fun n => Eq (missing (Prod.mk q n)) Nat.zero) :=
  (exists_knows (left q) (right q)).elim (fun w hw => Exists.intro (nat.list.code w)
    (congrArg (Option.rec (motive := fun _ => Nat) Nat.zero.succ (fun _ => Nat.zero))
      ((congrArg (fun w => lookup q (table w)) (nat.list.decode_code w)).trans
        ((congrArg (fun q => lookup q (table w)) (pair_unpair q)).symm.trans hw))))

/-- **Evaluation is total recursive**: the function that evaluates every program for a primitive
recursive function at every argument is total recursive. -/
theorem recursive_value : Recursive (fun n => value (left n) (right n)) :=
  have h := recursive_closed
  have open_ : Computable Recursive nat nat.list nat.list.decode := Exists.intro (fun n => n)
    (And.intro h.id (fun n => (Coding.bijective_list Coding.bijective_nat n).symm))
  have i := h.identity (nat.prod nat)
  have hm : Computable Recursive (nat.prod nat) nat missing :=
    h.optionCases (h.constant (nat.prod nat) nat Nat.zero.succ)
      (h.constant ((nat.prod nat).prod nat) nat Nat.zero)
      (computable_lookup h (h.fst i) (computable_table h (h.compose open_ (h.snd i))))
  have first := computable_search recursive_searchClosed (Coding.bijective_nat.recodes h) hm
    exists_not_missing
  h.computable_nat_iff.mp ((h.optionGetD (computable_lookup h (h.identity nat)
    (computable_table h (h.compose open_ first))) (h.constant nat nat Nat.zero)).congr (fun q =>
      congrArg (fun o : Option Nat => o.getD Nat.zero)
        (of_missing (isLeastZero_leastZero (exists_not_missing q)).left)))

/-- **Not every total recursive function is primitive recursive.** -/
theorem exists_recursive_not_primitiveRecursive :
    Exists (fun f : Nat → Nat => And (Recursive f) (Not (PrimitiveRecursive f))) :=
  Exists.intro _ (And.intro recursive_value not_primitiveRecursive_value)

end Program

end Omega.Computability

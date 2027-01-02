/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import OmegaInit.Data.List.Lemmas

public import OmegaMath.Algebra.Determinant.CharacteristicPolynomial
public import OmegaMath.Computability.EffectiveFunction.Polynomials

/-!
Omega original.

Determinants on codes. Over a commutative ring with computable operations the determinant of a
matrix of computable size with computable entries is computable, for every class of functions closed
under recursion, and so is the characteristic polynomial. The proof fills a table with the
determinants of all lists of rows whose code does not exceed that of the full list.
-/

noncomputable section

@[expose] public section

namespace Omega

open Computability
open Computability.Coding (nat)

/-- Triangular numbers grow. -/
theorem Pairing.triangle_mono {m n : Nat} (l : Nat.le m n) : Nat.le (triangle m) (triangle n) :=
  Nat.le.rec (motive := fun n _ => Nat.le (triangle m) (triangle n)) (Nat.le_refl (triangle m))
    (fun {n} _ ih => Nat.le_trans ih (Nat.le_add_right (triangle n) n.succ)) l

/-- The number of a pair grows with its second component. -/
theorem Pairing.pair_mono_right (a : Nat) {b d : Nat} (l : Nat.le b d) :
    Nat.le (pair a b) (pair a d) :=
  Nat.add_le_add (triangle_mono (Nat.add_le_add_left l a)) l

namespace Determinant

variable {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation}

/-- Every entry of a list together with the list of the other entries. -/
def splits {B : Type} (l : List B) : List (Prod B (List B)) :=
  List.rec (motive := fun _ => List (Prod B (List B))) List.nil
    (fun b l rest => List.cons (Prod.mk b l)
      (List.map (fun s : Prod B (List B) => Prod.mk s.fst (List.cons b s.snd)) rest)) l

/-- The alternating sum over a list of pairs. -/
def alternate {B : Type} (r : CommRingOps A relation) (u : B → A) (S : List B) : A :=
  List.rec (motive := fun _ => A) r.zero (fun s _ y => r.sub (u s) y) S

/-- The expansion along a column is the alternating sum over the splittings of the list of rows. -/
theorem expand_eq_alternate (m : Nat → Nat → A) (k : Nat) (L : List Nat) :
    ∀ g : List (Nat → A) → A, Eq (expand r k g (List.map m L))
      (alternate r (fun s : Prod Nat (List Nat) => r.mul (m s.fst k) (g (List.map m s.snd)))
        (splits L)) :=
  have fusion : ∀ {B D : Type} (φ : B → D) (u : D → A) (S : List B),
      Eq (alternate r u (List.map φ S)) (alternate r (fun s => u (φ s)) S) := fun φ u S =>
    List.rec (motive := fun S => Eq (alternate r u (List.map φ S))
      (alternate r (fun s => u (φ s)) S)) rfl (fun s _ ih => congrArg (r.sub (u (φ s))) ih) S
  List.rec (motive := fun L => ∀ g : List (Nat → A) → A, Eq (expand r k g (List.map m L))
      (alternate r (fun s : Prod Nat (List Nat) => r.mul (m s.fst k) (g (List.map m s.snd)))
        (splits L)))
    (fun _ => rfl)
    (fun b L ih g => congrArg (r.sub (r.mul (m b k) (g (List.map m L))))
      ((ih (fun l => g (List.cons (m b) l))).trans
        (fusion (fun s : Prod Nat (List Nat) => Prod.mk s.fst (List.cons b s.snd))
          (fun s : Prod Nat (List Nat) => r.mul (m s.fst k) (g (List.map m s.snd)))
          (splits L)).symm)) L

/-- Alternating sums over the same list agree if their terms agree for the members of the list. -/
theorem alternate_congr {B : Type} {u v : B → A} (S : List B) :
    (∀ s, List.Mem s S → Eq (u s) (v s)) → Eq (alternate r u S) (alternate r v S) :=
  List.rec (motive := fun S => (∀ s, List.Mem s S → Eq (u s) (v s)) →
      Eq (alternate r u S) (alternate r v S)) (fun _ => rfl)
    (fun s S ih e => Eq.map₂ r.sub (e s (List.Mem.head S))
      (ih (fun t m => e t (List.Mem.tail s m)))) S

private theorem forall_mem_map {B D : Type} (φ : B → D) {P : D → Prop} (S : List B) :
    (∀ s, List.Mem s S → P (φ s)) → ∀ s, List.Mem s (List.map φ S) → P s :=
  List.rec (motive := fun S => (∀ s, List.Mem s S → P (φ s)) →
      ∀ s, List.Mem s (List.map φ S) → P s) (fun _ _ m => False.elim (List.not_mem_nil m))
    (fun b S ih p s m => (List.mem_cons.mp m).elim
      (fun e => Eq.subst (motive := P) e.symm (p b (List.Mem.head S)))
      (ih (fun t m => p t (List.Mem.tail b m)) s)) S

/-- A splitting of a list of numbers consists of a member and of a list of members whose code is at
most the code of the list. -/
theorem mem_splits (L : List Nat) : ∀ s : Prod Nat (List Nat), List.Mem s (splits L) →
    And (List.Mem s.fst L) (And (∀ i, List.Mem i s.snd → List.Mem i L)
      (Nat.le (nat.list.code s.snd) (nat.list.code L))) :=
  List.rec (motive := fun L => ∀ s : Prod Nat (List Nat), List.Mem s (splits L) →
      And (List.Mem s.fst L) (And (∀ i, List.Mem i s.snd → List.Mem i L)
        (Nat.le (nat.list.code s.snd) (nat.list.code L))))
    (fun _ m => False.elim (List.not_mem_nil m))
    (fun b L ih s m => (List.mem_cons.mp m).elim
      (fun e => Eq.subst (motive := fun s : Prod Nat (List Nat) =>
          And (List.Mem s.fst (List.cons b L)) (And
            (∀ i, List.Mem i s.snd → List.Mem i (List.cons b L))
            (Nat.le (nat.list.code s.snd) (nat.list.code (List.cons b L))))) e.symm
        ⟨List.Mem.head L, fun _ m => List.Mem.tail b m,
          Nat.le_trans (Pairing.le_pair b (nat.list.code L)).right (Nat.le_succ _)⟩)
      (forall_mem_map (fun t : Prod Nat (List Nat) => Prod.mk t.fst (List.cons b t.snd)) (splits L)
        (P := fun s => And (List.Mem s.fst (List.cons b L)) (And
          (∀ i, List.Mem i s.snd → List.Mem i (List.cons b L))
          (Nat.le (nat.list.code s.snd) (nat.list.code (List.cons b L)))))
        (fun t ht =>
          have g := ih t ht
          ⟨List.Mem.tail b g.left, fun _ m => (List.mem_cons.mp m).elim
              (fun e => List.mem_cons.mpr (Or.inl e)) (fun m => List.Mem.tail b (g.right.left _ m)),
            Nat.succ_le_succ (Pairing.pair_mono_right b g.right.right)⟩) s)) L

/-- The rows of a matrix are the values at the list of their indices. -/
theorem rowsFrom_eq_map {B : Type} (m : Nat → B) (n : Nat) :
    ∀ k, Eq (rowsFrom n k m) (List.map m (rowsFrom n k (fun i => i))) :=
  Nat.rec (motive := fun n => ∀ k, Eq (rowsFrom n k m) (List.map m (rowsFrom n k (fun i => i))))
    (fun _ => rfl) (fun _ ih k => congrArg (List.cons (m k)) (ih k.succ)) n

private theorem lt_of_mem_rowsFrom (n : Nat) : ∀ {k i}, List.Mem i (rowsFrom n k (fun i => i)) →
    Nat.lt i (k.add n) :=
  Nat.rec (motive := fun n => ∀ {k i}, List.Mem i (rowsFrom n k (fun i => i)) →
      Nat.lt i (k.add n)) (fun m => False.elim (List.not_mem_nil m))
    (fun n ih k i m => (List.mem_cons.mp m).elim
      (fun e => Eq.subst (motive := fun i => Nat.lt i (k.add n.succ)) e.symm
        (Nat.succ_le_succ (Nat.le_add_right k n)))
      (fun m => Eq.subst (motive := Nat.lt i) (Nat.succ_add k n) (ih m))) n

/-- The determinant of selected rows depends only on the entries in its columns. -/
theorem minor_congr {m m' : Nat → Nat → A} (n : Nat) : ∀ (k : Nat) (L : List Nat),
    (∀ i, List.Mem i L → ∀ j, Nat.lt j n → Eq (m i (k.add j)) (m' i (k.add j))) →
      Eq (minor r n k (List.map m L)) (minor r n k (List.map m' L)) :=
  Nat.rec (motive := fun n => ∀ (k : Nat) (L : List Nat),
      (∀ i, List.Mem i L → ∀ j, Nat.lt j n → Eq (m i (k.add j)) (m' i (k.add j))) →
        Eq (minor r n k (List.map m L)) (minor r n k (List.map m' L)))
    (fun _ L _ => List.rec (motive := fun L => Eq (minor r Nat.zero Nat.zero (List.map m L))
      (minor r Nat.zero Nat.zero (List.map m' L))) rfl (fun _ _ _ => rfl) L)
    (fun n ih k L e => (expand_eq_alternate m k L (minor r n k.succ)).trans
      ((alternate_congr (splits L) (fun s hs =>
        have g := mem_splits L s hs
        Eq.map₂ r.mul (e s.fst g.left Nat.zero (Nat.zero_lt_succ n))
          (ih k.succ s.snd (fun i mi j l =>
            (congrArg (m i) (Nat.succ_add k j)).trans ((e i (g.right.left i mi) j.succ
              (Nat.succ_le_succ l)).trans (congrArg (m' i) (Nat.succ_add k j)).symm))))).trans
        (expand_eq_alternate m' k L (minor r n k.succ)).symm)) n

/-- The determinant of a matrix of size `n` depends only on the entries below `n`, also as a
computed element. -/
theorem det_congr_of_lt {n : Nat} {m m' : Nat → Nat → A}
    (e : ∀ i j, Nat.lt i n → Nat.lt j n → Eq (m i j) (m' i j)) : Eq (det r n m) (det r n m') :=
  have column : ∀ i j, Nat.lt i n → Nat.lt j n →
      Eq (m i (Nat.zero.add j)) (m' i (Nat.zero.add j)) := fun i j hi hj =>
    Eq.subst (motive := fun t => Eq (m i t) (m' i t)) (Nat.zero_add j).symm (e i j hi hj)
  (congrArg (minor r n Nat.zero) (rowsFrom_eq_map m n Nat.zero)).trans
    ((minor_congr n Nat.zero (rowsFrom n Nat.zero (fun i => i)) (fun i mi j l => column i j
      (Eq.subst (motive := Nat.lt i) (Nat.zero_add n) (lt_of_mem_rowsFrom n mi)) l)).trans
      (congrArg (minor r n Nat.zero) (rowsFrom_eq_map m' n Nat.zero)).symm)

/-- The computed characteristic polynomial of a matrix of size `n` depends only on the entries below
`n`. -/
theorem charpoly_congr_of_lt {n : Nat} {m m' : Nat → Nat → A}
    (e : ∀ i j, Nat.lt i n → Nat.lt j n → Eq (m i j) (m' i j)) :
    Eq (charpoly r n m) (charpoly r n m') :=
  det_congr_of_lt (fun i j hi hj => congrArg (fun t => (CoeffList.polyRing r).sub
    (pick (CoeffList.X r.toCommSemiringOps) (CoeffList.polyRing r).zero i j) (CoeffList.C t))
    (e i j hi hj))

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C) {X : Type u} {c : Coding X} {a : Coding A}
include h

/-- The splittings of a computable list are computable. -/
theorem computable_splits {B : Type} {b : Coding B} {l : X → List B}
    (hl : Computable C c b.list l) :
    Computable C c (b.prod b.list).list (fun x => splits (l x)) :=
  have i := h.identity (c.prod (b.prod (b.list.prod (b.prod b.list).list)))
  have j := h.identity ((c.prod (b.prod (b.list.prod (b.prod b.list).list))).prod (b.prod b.list))
  have longer := h.prodMk (h.fst (h.snd j)) (h.cons (h.fst (h.snd (h.fst j))) (h.snd (h.snd j)))
  h.listRec (s := fun q => List.cons (Prod.mk q.snd.fst q.snd.snd.fst)
      (List.map (fun s : Prod B (List B) => Prod.mk s.fst (List.cons q.snd.fst s.snd))
        q.snd.snd.snd))
    (h.constant c (b.prod b.list).list List.nil)
    (h.cons (h.prodMk (h.fst (h.snd i)) (h.fst (h.snd (h.snd i))))
      (h.listMap (f := fun q (s : Prod B (List B)) => Prod.mk s.fst (List.cons q.snd.fst s.snd))
        longer (h.snd (h.snd (h.snd i))))) hl

variable (hr : r.Effective C a)
include hr

/-- A computable alternating sum is computable. -/
theorem computable_alternate {B : Type} {b : Coding B} {u : X → B → A}
    (hu : Computable C (c.prod b) a (fun q => u q.fst q.snd)) {S : X → List B}
    (hS : Computable C c b.list S) : Computable C c a (fun x => alternate r (u x) (S x)) :=
  have i := h.identity (c.prod (b.prod (b.list.prod a)))
  have term := h.compose hu (h.prodMk (h.fst i) (h.fst (h.snd i)))
  have rest := h.compose hr.neg (h.snd (h.snd (h.snd i)))
  have sum := h.compose hr.semiring.add (h.prodMk term rest)
  h.listRec (s := fun q => r.sub (u q.fst q.snd.fst) q.snd.snd.snd) (h.constant c a r.zero) sum hS

/-- **The determinant is computable**: for a commutative ring with computable operations, computable
entries and a computable size. -/
theorem computable_det {m : X → Nat → Nat → A}
    (hm : Computable C (c.prod (nat.prod nat)) a (fun q => m q.fst q.snd.fst q.snd.snd))
    {n : X → Nat} (hn : Computable C c nat n) : Computable C c a (fun x => det r (n x) (m x)) :=
  let V : X → Nat → Nat → A := fun x k j =>
    minor r k ((n x).sub k) (List.map (m x) (nat.list.decode j))
  have recode : ∀ j, Eq (nat.list.code (nat.list.decode j)) j :=
    Coding.bijective_list Coding.bijective_nat
  have read : ∀ {Y : Type u} {d : Coding Y} {j : Y → Nat}, Computable C d nat j →
      Computable C d nat.list (fun y => nat.list.decode (j y)) := fun hj =>
    hj.elim (fun g hg => Exists.intro g (And.intro hg.left
      (fun y => (hg.right y).trans (recode _).symm)))
  have write : ∀ {Y : Type u} {d : Coding Y} {l : Y → List Nat}, Computable C d nat.list l →
      Computable C d nat (fun y => nat.list.code (l y)) := fun hl => hl
  have i := h.identity (c.prod nat)
  have j := h.identity (c.prod (nat.prod (nat.prod a.list)))
  have k := h.identity ((c.prod (nat.prod (nat.prod a.list))).prod (nat.prod nat.list))
  have column := h.natSub (h.compose hn (h.fst (h.fst k))) (h.natSucc (h.fst (h.snd (h.fst k))))
  have entry := h.compose hm (h.prodMk (h.fst (h.fst k)) (h.prodMk (h.fst (h.snd k)) column))
  have lower := h.computable_fetch r.zero (h.snd (h.snd (h.snd (h.fst k))))
    (write (h.snd (h.snd k)))
  have term := h.compose hr.semiring.mul (h.prodMk entry lower)
  have rows : Computable C c nat.list (fun x => rowsFrom (n x) Nat.zero (fun i => i)) :=
    have p := h.identity (c.prod (nat.prod nat.list))
    h.stateDescend (V := fun _ n k => rowsFrom n k (fun i => i)) (σ := nat)
      (next := fun q => q.snd.succ) (base := fun _ => List.nil)
      (step := fun q => List.cons q.snd.fst q.snd.snd) (h.natSucc (h.snd i))
      (h.constant (c.prod nat) nat.list List.nil) (h.cons (h.fst (h.snd p)) (h.snd (h.snd p)))
      (fun _ _ => rfl) (fun _ _ _ => rfl) hn (h.constant c nat Nat.zero)
  have full := h.below (V := V) r.zero
    (base := fun q => List.rec (motive := fun _ => A) r.one (fun _ _ _ => r.zero)
      (nat.list.decode q.snd))
    (step := fun q => alternate r (fun s => r.mul (m q.fst s.fst ((n q.fst).sub q.snd.fst.succ))
      (fetch r.zero q.snd.snd.snd (nat.list.code s.snd))) (splits (nat.list.decode q.snd.snd.fst)))
    (h.listCases (s := fun _ => r.zero) (h.constant (c.prod nat) a r.one)
      (h.constant ((c.prod nat).prod (nat.prod nat.list)) a r.zero) (read (h.snd i)))
    (computable_alternate h hr (u := fun q s => r.mul
        (m q.fst s.fst ((n q.fst).sub q.snd.fst.succ))
        (fetch r.zero q.snd.snd.snd (nat.list.code s.snd))) term
      (computable_splits h (read (h.fst (h.snd (h.snd j)))))) hn (write rows)
    (fun x j => List.rec (motive := fun l => Eq (List.rec (motive := fun _ => A) r.one
        (fun _ _ _ => r.zero) l) (minor r Nat.zero ((n x).sub Nat.zero) (List.map (m x) l))) rfl
      (fun _ _ _ => rfl) (nat.list.decode j))
    (fun x k j _ l e =>
      let L := nat.list.decode j
      let p := (n x).sub k.succ
      have next : Eq p.succ ((n x).sub k) := Nat.succ_pred_eq_of_ne_zero
        (Nat.ne_of_gt (Nat.zero_lt_sub_of_lt l))
      (alternate_congr (splits L) (fun s g => congrArg (r.mul (m x s.fst p))
        ((e (nat.list.code s.snd) (Eq.subst (motive := Nat.le (nat.list.code s.snd)) (recode j)
          (mem_splits L s g).right.right)).trans (Eq.map₂
            (fun i l => minor r k i (List.map (m x) l)) next.symm
            (nat.list.decode_code s.snd))))).trans
        (expand_eq_alternate (m x) p L (minor r k p.succ)).symm)
  full.congr (fun x => (Eq.map₂ (fun i l => minor r (n x) i (List.map (m x) l))
    (Nat.sub_self (n x)) (nat.list.decode_code _)).trans
      (congrArg (minor r (n x) Nat.zero) (rowsFrom_eq_map (m x) (n x) Nat.zero)).symm)

/-- **The characteristic polynomial is computable** from the size and the entries of a matrix. -/
theorem computable_charpoly {m : X → Nat → Nat → A}
    (hm : Computable C (c.prod (nat.prod nat)) a (fun q => m q.fst q.snd.fst q.snd.snd))
    {n : X → Nat} (hn : Computable C c nat n) :
    Computable C c a.list (fun x => charpoly r (n x) (m x)) :=
  have hP := CoeffList.effective_polyRing h hr
  let P := CoeffList.polyRing r
  let o := c.prod (nat.prod nat)
  have i := h.identity o
  have empty := h.constant o a.list List.nil
  have diagonal : Computable C o a.list (fun q => pick (CoeffList.X r.toCommSemiringOps) P.zero
      q.snd.fst q.snd.snd) :=
    (h.boolCases (h.constant o a.list P.zero) (h.constant o a.list (CoeffList.X
      r.toCommSemiringOps)) (h.natEq (h.fst (h.snd i)) (h.snd (h.snd i)))).congr (fun q =>
      Arithmetic.natEq_cases q.snd.fst q.snd.snd (fun t => Eq (Bool.rec (motive := fun _ => List A)
        P.zero (CoeffList.X r.toCommSemiringOps) t) (pick (CoeffList.X r.toCommSemiringOps) P.zero
          q.snd.fst q.snd.snd))
        (fun e => Eq.subst (motive := fun j => Eq (CoeffList.X r.toCommSemiringOps)
          (pick (CoeffList.X r.toCommSemiringOps) P.zero q.snd.fst j)) e (pick_self _ _ _).symm)
        (fun n => (pick_ne _ _ n).symm))
  have opposite := h.compose hP.neg (h.cons hm empty)
  have entry := h.compose hP.semiring.add (h.prodMk diagonal opposite)
  computable_det h hP entry hn

end Determinant

end Omega

/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.Recursive.List
public import OmegaMath.Computability.EffectiveFunction.Codes
public import OmegaMath.Data.FiniteRatio.Reduce

/-!
Omega original.

Further functions on codes of lists, for every class of functions closed under recursion: length,
append, map, reading an entry, recursion over a number or a list in which a state moves forward,
and recursion in which a value may use all values of the step before at smaller arguments. Also the
remainder and the greatest common divisor of natural numbers and the lowest terms of a ratio.
-/

noncomputable section

@[expose] public section

namespace Omega.Computability

open Coding (nat ratio interval)

/-- The values of `f` at the numbers below `b`, the last one first. -/
def table {Z : Type w} (f : Nat → Z) (b : Nat) : List Z :=
  Nat.rec (motive := fun _ => List Z) List.nil (fun i rest => List.cons (f i) rest) b

/-- The entry of a list that has `j` entries behind it, and `z` if there is none. -/
def fetch {Z : Type w} (z : Z) (T : List Z) (j : Nat) : Z :=
  List.rec (motive := fun _ => Z) z
    (fun a rest y => Bool.rec (motive := fun _ => Z) y a (Arithmetic.natEq rest.length j)) T

/-- A table of `b` values has `b` entries. -/
theorem length_table {Z : Type w} (f : Nat → Z) (b : Nat) : Eq (table f b).length b :=
  Nat.rec (motive := fun b => Eq (table f b).length b) rfl (fun _ ih => congrArg Nat.succ ih) b

/-- A table contains the value of `f` at every number below its length. -/
theorem fetch_table {Z : Type w} (z : Z) (f : Nat → Z) {j b : Nat} (l : Nat.lt j b) :
    Eq (fetch z (table f b) j) (f j) :=
  Nat.rec (motive := fun b => Nat.lt j b → Eq (fetch z (table f b) j) (f j))
    (fun l => False.elim (Nat.not_succ_le_zero j l))
    (fun b ih l =>
      Arithmetic.natEq_cases (table f b).length j
        (fun t => Eq (Bool.rec (motive := fun _ => Z) (fetch z (table f b) j) (f b) t) (f j))
        (fun e => congrArg f ((length_table f b).symm.trans e))
        (fun n => ih ((Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ l)).elim (fun l => l)
          (fun q => False.elim (n ((length_table f b).trans q.symm)))))) b l

/-- Two functions that agree below `b` have the same table of length `b`. -/
theorem table_congr {Z : Type w} {f g : Nat → Z} {b : Nat}
    (e : ∀ j, Nat.lt j b → Eq (f j) (g j)) : Eq (table f b) (table g b) :=
  Nat.rec (motive := fun b => (∀ j, Nat.lt j b → Eq (f j) (g j)) → Eq (table f b) (table g b))
    (fun _ => rfl) (fun b ih e => Eq.map₂ List.cons (e b (Nat.le_refl _))
      (ih (fun j l => e j (Nat.le_trans l (Nat.le_succ b))))) b e

namespace RecursionClosed

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {Y : Type v} {Z : Type w} {S : Type t}
variable {c : Coding X} {d : Coding Y} {e : Coding Z} {σ : Coding S}
include h

/-! ### Lists -/

/-- The distinction between the empty list and a first entry with a rest is computable. -/
theorem listCases {a : X → Z} {s : Prod X (Prod Y (List Y)) → Z} {l : X → List Y}
    (ha : Computable C c e a) (hs : Computable C (c.prod (d.prod d.list)) e s)
    (hl : Computable C c d.list l) :
    Computable C c e (fun x => List.rec (motive := fun _ => Z) (a x)
      (fun b m _ => s (Prod.mk x (Prod.mk b m))) (l x)) :=
  have i := h.identity (c.prod (d.prod (d.list.prod e)))
  h.listRec (s := fun q => s (Prod.mk q.fst (Prod.mk q.snd.fst q.snd.snd.fst))) ha
    (h.compose hs (h.prodMk (h.fst i) (h.prodMk (h.fst (h.snd i)) (h.fst (h.snd (h.snd i)))))) hl

/-- The length of a computable list is computable. -/
theorem listLength {l : X → List Y} (hl : Computable C c d.list l) :
    Computable C c nat (fun x => (l x).length) :=
  have i := h.identity (c.prod (d.prod (d.list.prod nat)))
  (h.listRec (s := fun q => q.snd.snd.snd.succ) (h.constant c nat Nat.zero)
    (h.natSucc (h.snd (h.snd (h.snd i)))) hl).congr (fun x =>
      List.rec (motive := fun l => Eq (List.rec (motive := fun _ => Nat) Nat.zero
        (fun _ _ n => n.succ) l) l.length) rfl (fun _ _ ih => congrArg Nat.succ ih) (l x))

/-- The list of the values of a computable function at the entries of a computable list is
computable. -/
theorem listMap {f : X → Y → Z} (hf : Computable C (c.prod d) e (fun q => f q.fst q.snd))
    {l : X → List Y} (hl : Computable C c d.list l) :
    Computable C c e.list (fun x => List.map (f x) (l x)) :=
  have i := h.identity (c.prod (d.prod (d.list.prod e.list)))
  (h.listRec (s := fun q => List.cons (f q.fst q.snd.fst) q.snd.snd.snd)
    (h.constant c e.list List.nil) (h.cons (h.compose hf (h.prodMk (h.fst i) (h.fst (h.snd i))))
      (h.snd (h.snd (h.snd i)))) hl).congr (fun x =>
      List.rec (motive := fun l => Eq (List.rec (motive := fun _ => List Z) List.nil
        (fun b _ m => List.cons (f x b) m) l) (List.map (f x) l)) rfl
        (fun b _ ih => congrArg (List.cons (f x b)) ih) (l x))

/-! ### Recursion with a moving state -/

/-- **Recursion with a moving state.** Let `V x 0 s` be computable, and let `V x (k + 1) s` be
computed from the value of `V x k` at the next state. Then `V x n s` is computable. -/
theorem stateDescend {V : X → Nat → S → Z} {next : Prod X S → S} {base : Prod X S → Z}
    {step : Prod X (Prod S Z) → Z} (hnext : Computable C (c.prod σ) σ next)
    (hb : Computable C (c.prod σ) e base) (hs : Computable C (c.prod (σ.prod e)) e step)
    (first : ∀ x s, Eq (base (Prod.mk x s)) (V x Nat.zero s))
    (forward : ∀ x k s, Eq (step (Prod.mk x (Prod.mk s (V x k (next (Prod.mk x s))))))
      (V x k.succ s))
    {n : X → Nat} (hn : Computable C c nat n) {s : X → S} (hS : Computable C c σ s) :
    Computable C c e (fun x => V x (n x) (s x)) :=
  let state : X → Nat → S := fun x j =>
    Nat.rec (motive := fun _ => S) (s x) (fun _ t => next (Prod.mk x t)) j
  have i := h.identity (c.prod nat)
  have j := h.identity ((c.prod nat).prod (nat.prod σ))
  have k := h.identity (c.prod (nat.prod e))
  have advance := h.compose hnext (h.prodMk (h.fst (h.fst j)) (h.snd (h.snd j)))
  have hstate : Computable C (c.prod nat) σ (fun q => state q.fst q.snd) :=
    h.natRec (s := fun q => next (Prod.mk q.fst.fst q.snd.snd)) (h.compose hS (h.fst i))
      advance (h.snd i)
  have at_ : Computable C (c.prod (nat.prod e)) σ (fun q => state q.fst q.snd.fst) :=
    h.compose hstate (h.prodMk (h.fst k) (h.fst (h.snd k)))
  h.descend (V := fun x k j => V x k (state x j))
    (base := fun q => base (Prod.mk q.fst (state q.fst q.snd)))
    (step := fun q => step (Prod.mk q.fst (Prod.mk (state q.fst q.snd.fst) q.snd.snd)))
    (h.compose hb (h.prodMk (h.fst i) hstate))
    (h.compose hs (h.prodMk (h.fst k) (h.prodMk at_ (h.snd (h.snd k)))))
    (fun x j => first x (state x j)) (fun x k j => forward x k (state x j)) hn

/-- **Recursion over a list with a moving state.** Let the value at the empty list be computable for
every state, and let the value at a list be computed from its first entry, its rest, the state and
the value at the rest for the next state. Then the value is computable. -/
theorem listDescend {V : X → List Y → S → Z} {next : Prod X (Prod Y S) → S}
    {base : Prod X S → Z} {step : Prod X (Prod Y (Prod (List Y) (Prod S Z))) → Z}
    (hnext : Computable C (c.prod (d.prod σ)) σ next) (hb : Computable C (c.prod σ) e base)
    (hs : Computable C (c.prod (d.prod (d.list.prod (σ.prod e)))) e step)
    (first : ∀ x s, Eq (base (Prod.mk x s)) (V x List.nil s))
    (forward : ∀ x b m s, Eq (step (Prod.mk x (Prod.mk b (Prod.mk m (Prod.mk s
      (V x m (next (Prod.mk x (Prod.mk b s))))))))) (V x (List.cons b m) s))
    {l : X → List Y} (hl : Computable C c d.list l) {s : X → S} (hS : Computable C c σ s) :
    Computable C c e (fun x => V x (l x) (s x)) :=
  let W : X → Nat → Prod (List Y) S → Z := fun x k =>
    Nat.rec (motive := fun _ => Prod (List Y) S → Z) (fun z => base (Prod.mk x z.snd))
      (fun _ v z => List.rec (motive := fun _ => Z) (base (Prod.mk x z.snd))
        (fun b m _ => step (Prod.mk x (Prod.mk b (Prod.mk m (Prod.mk z.snd
          (v (Prod.mk m (next (Prod.mk x (Prod.mk b z.snd)))))))))) z.fst) k
  have i := h.identity (c.prod (d.list.prod σ))
  have j := h.identity ((c.prod (d.list.prod σ)).prod (d.prod d.list))
  have k := h.identity (c.prod ((d.list.prod σ).prod e))
  have m := h.identity ((c.prod ((d.list.prod σ).prod e)).prod (d.prod d.list))
  have advance := h.compose hnext (h.prodMk (h.fst (h.fst j))
    (h.prodMk (h.fst (h.snd j)) (h.snd (h.snd (h.fst j)))))
  have proceed := h.compose hs (h.prodMk (h.fst (h.fst m)) (h.prodMk (h.fst (h.snd m))
    (h.prodMk (h.snd (h.snd m)) (h.prodMk (h.snd (h.fst (h.snd (h.fst m))))
      (h.snd (h.snd (h.fst m)))))))
  have t : Computable C c e (fun x => W x (l x).length (Prod.mk (l x) (s x))) :=
    h.stateDescend (V := W) (σ := d.list.prod σ) (s := fun x => Prod.mk (l x) (s x))
      (next := fun q => List.rec (motive := fun _ => Prod (List Y) S) q.snd
        (fun b m _ => Prod.mk m (next (Prod.mk q.fst (Prod.mk b q.snd.snd)))) q.snd.fst)
      (base := fun q => base (Prod.mk q.fst q.snd.snd))
      (step := fun q => List.rec (motive := fun _ => Z) (base (Prod.mk q.fst q.snd.fst.snd))
        (fun b m _ => step (Prod.mk q.fst (Prod.mk b (Prod.mk m
          (Prod.mk q.snd.fst.snd q.snd.snd))))) q.snd.fst.fst)
      (h.listCases (s := fun q => Prod.mk q.snd.snd
          (next (Prod.mk q.fst.fst (Prod.mk q.snd.fst q.fst.snd.snd)))) (h.snd i)
        (h.prodMk (h.snd (h.snd j)) advance) (h.fst (h.snd i)))
      (h.compose hb (h.prodMk (h.fst i) (h.snd (h.snd i))))
      (h.listCases (s := fun q => step (Prod.mk q.fst.fst (Prod.mk q.snd.fst (Prod.mk q.snd.snd
          (Prod.mk q.fst.snd.fst.snd q.fst.snd.snd)))))
        (h.compose hb (h.prodMk (h.fst k) (h.snd (h.fst (h.snd k)))))
        proceed (h.fst (h.fst (h.snd k))))
      (fun _ _ => rfl)
      (fun x k z => List.rec (motive := fun l => ∀ s, Eq
          (List.rec (motive := fun _ => Z) (base (Prod.mk x s)) (fun b m _ => step (Prod.mk x
            (Prod.mk b (Prod.mk m (Prod.mk s (W x k (List.rec (motive := fun _ => Prod (List Y) S)
              (Prod.mk l s) (fun b m _ => Prod.mk m (next (Prod.mk x (Prod.mk b s)))) l)))))))
            l) (W x k.succ (Prod.mk l s))) (fun _ => rfl) (fun _ _ _ _ => rfl) z.fst z.snd)
      (h.listLength hl) (h.prodMk hl hS)
  t.congr (fun x =>
    have along : ∀ l s, Eq (W x l.length (Prod.mk l s)) (V x l s) := fun l =>
      List.rec (motive := fun l => ∀ s, Eq (W x l.length (Prod.mk l s)) (V x l s)) (first x)
        (fun b m ih s => (congrArg (fun y => step (Prod.mk x (Prod.mk b (Prod.mk m
          (Prod.mk s y))))) (ih (next (Prod.mk x (Prod.mk b s))))).trans (forward x b m s)) l
    along (l x) (s x))

/-! ### Recursion on tables -/

/-- The table of a computable function is computable. -/
theorem computable_table {f : X → Nat → Z}
    (hf : Computable C (c.prod nat) e (fun q => f q.fst q.snd)) {b : X → Nat}
    (hb : Computable C c nat b) : Computable C c e.list (fun x => table (f x) (b x)) :=
  have i := h.identity (c.prod (nat.prod e.list))
  h.natRec (s := fun q => List.cons (f q.fst q.snd.fst) q.snd.snd) (h.constant c e.list List.nil)
    (h.cons (h.compose hf (h.prodMk (h.fst i) (h.fst (h.snd i)))) (h.snd (h.snd i))) hb

/-- Reading an entry of a computable table is computable. -/
theorem computable_fetch (z : Z) {T : X → List Z} (hT : Computable C c e.list T) {j : X → Nat}
    (hj : Computable C c nat j) : Computable C c e (fun x => fetch z (T x) (j x)) :=
  have i := h.identity (c.prod (e.prod (e.list.prod e)))
  (h.listRec (s := fun q => Bool.rec (motive := fun _ => Z) q.snd.snd.snd q.snd.fst
      (Arithmetic.natEq q.snd.snd.fst.length (j q.fst))) (h.constant c e z)
    (h.boolCases (h.snd (h.snd (h.snd i))) (h.fst (h.snd i))
      (h.natEq (h.listLength (h.fst (h.snd (h.snd i)))) (h.compose hj (h.fst i)))) hT).congr
    (fun _ => rfl)

/-- **Recursion on all smaller arguments.** Let `V x 0 j` be computable, and for `k` below `n` let
`V x (k + 1) j` be computed from a table that contains the values `V x k i` for all `i` up to `j`.
Then `V x n m` is computable. -/
theorem below {V : X → Nat → Nat → Z} (z : Z) {base : Prod X Nat → Z}
    {step : Prod X (Prod Nat (Prod Nat (List Z))) → Z} (hb : Computable C (c.prod nat) e base)
    (hs : Computable C (c.prod (nat.prod (nat.prod e.list))) e step)
    {n m : X → Nat} (hn : Computable C c nat n) (hm : Computable C c nat m)
    (first : ∀ x j, Eq (base (Prod.mk x j)) (V x Nat.zero j))
    (forward : ∀ x k j T, Nat.lt k (n x) → (∀ i, Nat.le i j → Eq (fetch z T i) (V x k i)) →
      Eq (step (Prod.mk x (Prod.mk k (Prod.mk j T)))) (V x k.succ j)) :
    Computable C c e (fun x => V x (n x) (m x)) :=
  let run : X → Nat → List Z := fun x k => Nat.rec (motive := fun _ => List Z)
    (table (fun j => base (Prod.mk x j)) (m x).succ)
    (fun k T => table (fun j => step (Prod.mk x (Prod.mk k (Prod.mk j T)))) (m x).succ) k
  have i := h.identity (c.prod (nat.prod e.list))
  have j := h.identity ((c.prod (nat.prod e.list)).prod nat)
  have t : Computable C c e.list (fun x => run x (n x)) :=
    h.natRec (s := fun q => table (fun j => step (Prod.mk q.fst (Prod.mk q.snd.fst
        (Prod.mk j q.snd.snd)))) (m q.fst).succ)
      (h.computable_table (f := fun x j => base (Prod.mk x j)) hb (h.natSucc hm))
      (h.computable_table (f := fun q j => step (Prod.mk q.fst (Prod.mk q.snd.fst
          (Prod.mk j q.snd.snd))))
        (h.compose hs (h.prodMk (h.fst (h.fst j)) (h.prodMk (h.fst (h.snd (h.fst j)))
          (h.prodMk (h.snd j) (h.snd (h.snd (h.fst j)))))))
        (h.natSucc (h.compose hm (h.fst i)))) hn
  (h.computable_fetch z t hm).congr (fun x =>
    have along : ∀ k, Nat.le k (n x) → Eq (run x k) (table (V x k) (m x).succ) := fun k =>
      Nat.rec (motive := fun k => Nat.le k (n x) → Eq (run x k) (table (V x k) (m x).succ))
        (fun _ => table_congr (fun j _ => first x j))
        (fun k ih b => table_congr (fun j l => forward x k j (run x k) b (fun i g =>
          (congrArg (fun T => fetch z T i) (ih (Nat.le_trans (Nat.le_succ k) b))).trans
            (fetch_table z (V x k) (Nat.le_trans (Nat.succ_le_succ g) l))))) k
    (congrArg (fun T => fetch z T (m x)) (along (n x) (Nat.le_refl _))).trans
      (fetch_table z (V x (n x)) (Nat.le_refl _)))

/-! ### Divisors and lowest terms -/

/-- The whole part of the quotient of two computable numbers is computable. -/
theorem natQuotient {m n : X → Nat} (hm : Computable C c nat m) (hn : Computable C c nat n) :
    Computable C c nat (fun x => Nat.div (m x) (n x)) :=
  -- add one to the quotient as long as the product does not exceed the dividend
  let count : Nat → Nat → Nat := fun n m => Nat.rec (motive := fun _ => Nat) Nat.zero
    (fun k q => Bool.rec (motive := fun _ => Nat) q q.succ (Nat.ble (q.succ.mul n.succ) k.succ)) m
  have i := h.identity ((c.prod nat).prod (nat.prod nat))
  have next := h.natSucc (h.snd (h.snd i))
  have divisor := h.natSucc (h.snd (h.fst i))
  have product := h.natMul next divisor
  have main : Computable C (c.prod nat) nat (fun q => count q.snd (m q.fst)) :=
    h.natRec (s := fun q => Bool.rec (motive := fun _ => Nat) q.snd.snd q.snd.snd.succ
        (Nat.ble (q.snd.snd.succ.mul q.fst.snd.succ) q.snd.fst.succ))
      (h.constant (c.prod nat) nat Nat.zero)
      (h.boolCases (h.snd (h.snd i)) next (h.natBle product
        (h.natSucc (h.fst (h.snd i))))) (h.compose hm (h.fst (h.identity (c.prod nat))))
  have along : ∀ n m, Eq (count n m) (Nat.div m n.succ) := fun n m =>
    have positive := Nat.zero_lt_succ n
    Nat.rec (motive := fun m => Eq (count n m) (Nat.div m n.succ)) (Nat.zero_div n.succ).symm
      (fun k ih =>
        let q := Nat.div k n.succ
        let r := Nat.div k.succ n.succ
        have upper : Nat.le r q.succ :=
          have bound : ∀ r : Nat, Nat.le (r.mul n.succ) k.succ → Nat.le r q.succ := fun r =>
            Nat.rec (motive := fun r => Nat.le (r.mul n.succ) k.succ → Nat.le r q.succ)
              (fun _ => Nat.zero_le _)
              (fun r _ l => Nat.succ_le_succ ((Nat.le_div_iff_mul_le positive).mpr
                (Nat.le_trans (Nat.le_add_right (r.mul n.succ) n)
                  (Nat.le_of_succ_le_succ (Eq.subst (motive := fun t => Nat.le t k.succ)
                    (Nat.succ_mul r n.succ) l))))) r
          bound r (Nat.div_mul_le_self k.succ n.succ)
        have lower : Nat.le q r := (Nat.le_div_iff_mul_le positive).mpr
          (Nat.le_trans (Nat.div_mul_le_self k n.succ) (Nat.le_succ k))
        have split : ∀ t : Bool, Eq (Nat.ble (q.succ.mul n.succ) k.succ) t →
            Eq (Bool.rec (motive := fun _ => Nat) q q.succ t) r := fun t =>
          Bool.rec (motive := fun t => Eq (Nat.ble (q.succ.mul n.succ) k.succ) t →
              Eq (Bool.rec (motive := fun _ => Nat) q q.succ t) r)
            (fun e => Nat.le_antisymm lower ((Nat.lt_or_ge q r).elim
              (fun l => False.elim (Bool.ne_false_of_eq_true
                (Nat.ble_eq_true_of_le ((Nat.le_div_iff_mul_le positive).mp l)) e)) (fun l => l)))
            (fun e => Nat.le_antisymm ((Nat.le_div_iff_mul_le positive).mpr
              (Nat.le_of_ble_eq_true e)) upper) t
        (congrArg (fun q : Nat => Bool.rec (motive := fun _ => Nat) q q.succ
          (Nat.ble (q.succ.mul n.succ) k.succ)) ih).trans (split _ rfl)) m
  (h.natCases (s := fun q => count q.snd (m q.fst)) (h.constant c nat Nat.zero) main hn).congr
    (fun x => Nat.rec (motive := fun n => Eq (Nat.rec (motive := fun _ => Nat) Nat.zero
      (fun n _ => count n (m x)) n) (Nat.div (m x) n)) (Nat.div_zero (m x)).symm
      (fun n _ => along n (m x)) (n x))

/-- The remainder of two computable numbers is computable. -/
theorem natMod {m n : X → Nat} (hm : Computable C c nat m) (hn : Computable C c nat n) :
    Computable C c nat (fun x => Nat.mod (m x) (n x)) :=
  (h.natSub hm (h.natMul hn (h.natQuotient hm hn))).congr
    (fun x => (Nat.mod_def (m x) (n x)).symm)

/-- The greatest common divisor of two computable numbers is computable. -/
theorem natGcd {m n : X → Nat} (hm : Computable C c nat m) (hn : Computable C c nat n) :
    Computable C c nat (fun x => Nat.gcd (m x) (n x)) :=
  let steps : Nat → Prod Nat Nat → Nat := fun k => Nat.rec (motive := fun _ => Prod Nat Nat → Nat)
    (fun p => p.snd) (fun _ v p => Nat.rec (motive := fun _ => Nat) p.snd
      (fun a _ => v (Prod.mk (Nat.mod p.snd a.succ) a.succ)) p.fst) k
  have i := h.identity (c.prod (nat.prod nat))
  have j := h.identity ((c.prod (nat.prod nat)).prod nat)
  have k := h.identity (c.prod ((nat.prod nat).prod nat))
  have l := h.identity ((c.prod ((nat.prod nat).prod nat)).prod nat)
  have dividend := h.snd (h.snd (h.fst j))
  have remainder := h.natMod dividend (h.natSucc (h.snd j))
  have t : Computable C c nat (fun x => steps (m x).succ (Prod.mk (m x) (n x))) :=
    h.stateDescend (V := fun _ => steps) (σ := nat.prod nat) (s := fun x => Prod.mk (m x) (n x))
      (next := fun q => Nat.rec (motive := fun _ => Prod Nat Nat) q.snd
        (fun a _ => Prod.mk (Nat.mod q.snd.snd a.succ) a.succ) q.snd.fst)
      (base := fun q => q.snd.snd)
      (step := fun q => Nat.rec (motive := fun _ => Nat) q.snd.fst.snd (fun _ _ => q.snd.snd)
        q.snd.fst.fst)
      (h.natCases (s := fun q => Prod.mk (Nat.mod q.fst.snd.snd q.snd.succ) q.snd.succ) (h.snd i)
        (h.prodMk remainder (h.natSucc (h.snd j)))
        (h.fst (h.snd i)))
      (h.snd (h.snd i))
      (h.natCases (s := fun q => q.fst.snd.snd) (h.snd (h.fst (h.snd k))) (h.snd (h.snd (h.fst l)))
        (h.fst (h.fst (h.snd k))))
      (fun _ _ => rfl)
      (fun _ k p => Nat.rec (motive := fun a => ∀ b, Eq
          (Nat.rec (motive := fun _ => Nat) b (fun _ _ => steps k
            (Nat.rec (motive := fun _ => Prod Nat Nat) (Prod.mk a b)
              (fun a _ => Prod.mk (Nat.mod b a.succ) a.succ) a)) a) (steps k.succ (Prod.mk a b)))
        (fun _ => rfl) (fun _ _ _ => rfl) p.fst p.snd)
      (h.natSucc hm) (h.prodMk hm hn)
  have along : ∀ k a b, Nat.lt a k → Eq (steps k (Prod.mk a b)) (Nat.gcd a b) := fun k =>
    Nat.rec (motive := fun k => ∀ a b, Nat.lt a k → Eq (steps k (Prod.mk a b)) (Nat.gcd a b))
      (fun a _ l => False.elim (Nat.not_succ_le_zero a l))
      (fun k ih a b => Nat.rec (motive := fun a => Nat.lt a k.succ →
          Eq (steps k.succ (Prod.mk a b)) (Nat.gcd a b))
        (fun _ => (Nat.gcd_zero_left b).symm)
        (fun a _ l => (ih (Nat.mod b a.succ) a.succ (Nat.le_trans
          (Nat.mod_lt b (Nat.succ_le_succ (Nat.zero_le a))) (Nat.le_of_succ_le_succ l))).trans
          (Nat.gcd_succ a b).symm) a) k
  t.congr (fun x => along (m x).succ (m x) (n x) (Nat.le_refl _))

/-- The test of a computable ratio for zero is computable. -/
theorem ratioIsZero {f : X → FiniteRatio} (hf : Computable C c ratio f) :
    Computable C c Coding.bool (fun x => (f x).isZero) :=
  h.intCases (f := fun q => Nat.rec (motive := fun _ => Bool) .true (fun _ _ => .false) q.snd)
    (g := fun _ => .false)
    (h.natCases (s := fun _ => Bool.false) (h.constant _ Coding.bool .true)
      (h.constant _ Coding.bool .false) (h.snd (h.identity _)))
    (h.constant _ Coding.bool .false) (h.num hf)

/-- A computable ratio in lowest terms is computable. -/
theorem ratioReduce {f : X → FiniteRatio} (hf : Computable C c ratio f) :
    Computable C c ratio (fun x => (f x).reduce) :=
  let g : X → Nat := fun x => Nat.gcd (Int.natAbs (f x).num) (f x).denPred.succ
  have hg : Computable C c nat g := h.natGcd (h.natAbs (h.num hf)) (h.natSucc (h.denPred hf))
  have i := h.identity (c.prod nat)
  have part := h.compose hg (h.fst i)
  h.ratioMk (h.intCases (f := fun q => Int.ofNat (Nat.div q.snd (g q.fst)))
      (g := fun q => (Int.ofNat (Nat.div q.snd.succ (g q.fst))).neg)
      (h.ofNat (h.natQuotient (h.snd i) part))
      (h.intNeg (h.ofNat (h.natQuotient (h.natSucc (h.snd i)) part))) (h.num hf))
    (h.natPred (h.natQuotient (h.natSucc (h.denPred hf)) hg))

end RecursionClosed

end Omega.Computability

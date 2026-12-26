/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Data.Pigeonhole

/-!
Omega original.

Orbits of a map on finitely many states. Such an orbit enters a cycle, and the number of steps
before the cycle plus the length of the cycle is at most the number of states.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteOrbit

open Omega

/-- The state after `t` steps of `F` from the state `x`. -/
def orbit {S : Type u} (F : S → S) (x : S) (t : Nat) : S :=
  Nat.rec (motive := fun _ => S) x (fun _ y => F y) t

/-- Running `s` steps and then `t` more steps is running `s + t` steps. -/
theorem orbit_add {S : Type u} (F : S → S) (x : S) (s t : Nat) :
    Eq (orbit F x (s.add t)) (orbit F (orbit F x s) t) :=
  Nat.rec (motive := fun t => Eq (orbit F x (s.add t)) (orbit F (orbit F x s) t)) rfl
    (fun _ ih => congrArg F ih) t

/-- Two equal states of an orbit stay equal after the same number of further steps. -/
theorem orbit_eq_add {S : Type u} {F : S → S} {x : S} {s t : Nat}
    (h : Eq (orbit F x s) (orbit F x t)) (d : Nat) :
    Eq (orbit F x (s.add d)) (orbit F x (t.add d)) :=
  (orbit_add F x s d).trans ((congrArg (fun y => orbit F y d) h).trans (orbit_add F x t d).symm)

/-- One return after `p` steps at time `μ` makes `p` a period from time `μ` on. -/
theorem periodic_of_return {S : Type u} {F : S → S} {x : S} {μ p : Nat}
    (h : Eq (orbit F x (μ.add p)) (orbit F x μ)) {t : Nat} (ht : Nat.le μ t) :
    Eq (orbit F x (t.add p)) (orbit F x t) :=
  (Nat.exists_eq_add_of_le ht).elim (fun d hd =>
    have shift : Eq (t.add p) ((μ.add p).add d) :=
      (congrArg (fun n : Nat => n.add p) hd).trans (Nat.add_right_comm μ d p)
    (congrArg (orbit F x) shift).trans ((orbit_eq_add h d).trans
      (congrArg (orbit F x) hd).symm))

/-- After the time `μ` the orbit also returns after every multiple of the period. -/
theorem orbit_add_mul {S : Type u} {F : S → S} {x : S} {μ p : Nat}
    (h : Eq (orbit F x (μ.add p)) (orbit F x μ)) {t : Nat} (ht : Nat.le μ t) (k : Nat) :
    Eq (orbit F x (t.add (p.mul k))) (orbit F x t) :=
  Nat.rec (motive := fun k => Eq (orbit F x (t.add (p.mul k))) (orbit F x t)) rfl
    (fun k ih => (congrArg (orbit F x) (Nat.add_assoc t (p.mul k) p).symm).trans
      ((periodic_of_return h (Nat.le_trans ht (Nat.le_add_right t (p.mul k)))).trans ih)) k

/-- **Orbits of finitely many states become periodic within the number of states.** If the first
`n + 1` states of an orbit lie in a list of length `n`, there are `μ` and `p > 0` with
`μ + p ≤ n` such that the orbit, and every readout of it, has period `p` from step `μ` on. -/
theorem exists_period {S : Type u} {O : Type v} (F : S → S) (q : S → O) (x : S) (states : List S)
    (cover : ∀ t, Nat.le t states.length → List.Mem (orbit F x t) states) :
    Exists (fun μ => Exists (fun p => And (Nat.lt Nat.zero p)
      (And (Nat.le (μ.add p) states.length) (∀ t, Nat.le μ t →
        And (Eq (orbit F x (t.add p)) (orbit F x t))
          (Eq (q (orbit F x (t.add p))) (q (orbit F x t))))))) :=
  (Pigeonhole.exists_eq_of_mem states (orbit F x) cover).elim (fun i hi => hi.elim (fun _ hj =>
    (Nat.exists_eq_add_of_le (Nat.le_of_lt hj.left)).elim (fun p hp =>
      have positive : Nat.lt Nat.zero p := Nat.pos_of_ne_zero (fun e =>
        Nat.ne_of_lt hj.left (hp.trans (congrArg i.add e)).symm)
      have back : Eq (orbit F x (i.add p)) (orbit F x i) :=
        (congrArg (orbit F x) hp.symm).trans hj.right.right.symm
      Exists.intro i (Exists.intro p (And.intro positive (And.intro
        (Eq.subst (motive := fun n => Nat.le n states.length) hp hj.right.left)
        (fun _ ht =>
          have e := periodic_of_return back ht
          And.intro e (congrArg q e))))))))

/-- If an orbit has period `p` from step `μ` on, its first `μ + p` states are all its states. -/
theorem mem_first_of_return {S : Type u} {F : S → S} {x : S} {μ p : Nat} (hp : Nat.lt Nat.zero p)
    (h : Eq (orbit F x (μ.add p)) (orbit F x μ)) (t : Nat) :
    List.Mem (orbit F x t) (List.map (orbit F x) (Pigeonhole.below (μ.add p))) :=
  Arithmetic.strongInduction (P := fun t =>
      List.Mem (orbit F x t) (List.map (orbit F x) (Pigeonhole.below (μ.add p))))
    (fun t ih => (Nat.lt_or_ge t (μ.add p)).elim
      (fun l => List.mem_map_of_mem (Pigeonhole.mem_below.mpr l))
      (fun g => (Nat.exists_eq_add_of_le g).elim (fun d hd =>
        let r := μ.add d
        have e : Eq t (r.add p) := hd.trans (Nat.add_right_comm μ p d)
        have lt : Nat.lt r t := Eq.subst (motive := Nat.lt r) e.symm (Nat.lt_add_of_pos_right hp)
        have same : Eq (orbit F x t) (orbit F x r) := (congrArg (orbit F x) e).trans
          (periodic_of_return h (Nat.le_add_right μ d))
        Eq.subst (motive := fun y => List.Mem y
          (List.map (orbit F x) (Pigeonhole.below (μ.add p)))) same.symm (ih r lt)))) t

/-- An orbit stays in some list of at most `n` states exactly when it has a period `p > 0` from
some step `μ` on with `μ + p ≤ n`. -/
theorem finite_iff_periodic {S : Type u} (F : S → S) (x : S) (n : Nat) :
    Iff (Exists (fun states : List S => And (Nat.le states.length n)
        (∀ t, List.Mem (orbit F x t) states)))
      (Exists (fun μ => Exists (fun p => And (Nat.lt Nat.zero p) (And (Nat.le (μ.add p) n)
        (∀ t, Nat.le μ t → Eq (orbit F x (t.add p)) (orbit F x t)))))) :=
  Iff.intro
    (fun h => h.elim (fun states hs =>
      (exists_period F (fun y => y) x states (fun t _ => hs.right t)).elim (fun μ hμ =>
        hμ.elim (fun p hp => Exists.intro μ (Exists.intro p (And.intro hp.left (And.intro
          (Nat.le_trans hp.right.left hs.left)
          (fun t ht => (hp.right.right t ht).left))))))))
    (fun h => h.elim (fun μ hμ => hμ.elim (fun p hp =>
      let first := Pigeonhole.below (μ.add p)
      have length : Eq (List.map (orbit F x) first).length (μ.add p) :=
        (List.length_map (orbit F x)).trans (Pigeonhole.length_below (μ.add p))
      Exists.intro (List.map (orbit F x) first) (And.intro
        (Eq.subst (motive := fun m => Nat.le m n) length.symm hp.right.left)
        (mem_first_of_return hp.left (hp.right.right μ (Nat.le_refl μ)))))))

/-! ### The exact entry time and period -/

/-- `μ` and `p` describe all coincidences of the orbit: the states at times `s` and `s + d` agree
exactly when `d = 0`, or `μ ≤ s` and `p` divides `d`. -/
def Exact {S : Type u} (F : S → S) (x : S) (μ p : Nat) : Prop :=
  ∀ s d, Iff (Eq (orbit F x s) (orbit F x (s.add d)))
    (Or (Eq d Nat.zero) (And (Nat.le μ s) (Arithmetic.Dvd p d)))

/-- If the first `μ + p` states are pairwise different and the next one is the state at time `μ`,
then `μ` and `p` describe all coincidences of the orbit. -/
theorem exact_of_first_return {S : Type u} {F : S → S} {x : S} {μ p : Nat}
    (hp : Nat.lt Nat.zero p) (h : Eq (orbit F x (μ.add p)) (orbit F x μ))
    (different : ∀ i j, Nat.lt i j → Nat.lt j (μ.add p) →
      Not (Eq (orbit F x i) (orbit F x j))) : Exact F x μ p :=
  let Normal := fun t : Nat => Exists (fun r => Exists (fun k => And (Nat.lt r (μ.add p))
    (And (Eq t (r.add (p.mul k))) (And (Or (Eq k Nat.zero) (Nat.le μ r))
      (Eq (orbit F x t) (orbit F x r))))))
  have normal : ∀ t, Normal t := fun t => Arithmetic.strongInduction (P := Normal)
    (fun t ih => (Nat.lt_or_ge t (μ.add p)).elim
      (fun l => Exists.intro t (Exists.intro Nat.zero (And.intro l
        (And.intro rfl (And.intro (Or.inl rfl) rfl)))))
      (fun g => (Nat.exists_eq_add_of_le g).elim (fun d hd =>
        let u := μ.add d
        have e : Eq t (u.add p) := hd.trans (Nat.add_right_comm μ p d)
        have lt : Nat.lt u t := Eq.subst (motive := Nat.lt u) e.symm (Nat.lt_add_of_pos_right hp)
        have same : Eq (orbit F x t) (orbit F x u) := (congrArg (orbit F x) e).trans
          (periodic_of_return h (Nat.le_add_right μ d))
        (ih u lt).elim (fun r hr => hr.elim (fun k hk =>
          have time : Eq t (r.add (p.mul k.succ)) := e.trans
            ((congrArg (fun n : Nat => n.add p) hk.right.left).trans
              (Nat.add_assoc r (p.mul k) p))
          have late : Nat.le μ r := hk.right.right.left.elim
            (fun z => Eq.subst (motive := Nat.le μ)
              (hk.right.left.trans (congrArg (fun k => r.add (p.mul k)) z))
              (Nat.le_add_right μ d))
            (fun l => l)
          Exists.intro r (Exists.intro k.succ (And.intro hk.left (And.intro time
            (And.intro (Or.inr late) (same.trans hk.right.right.right)))))))))) t
  fun s d => Iff.intro
    (fun e => (Nat.eq_zero_or_pos d).elim Or.inl (fun hd => Or.inr
      ((normal s).elim (fun r hr => hr.elim (fun a ha =>
        (normal (s.add d)).elim (fun r' hr' => hr'.elim (fun b hb =>
          have states : Eq (orbit F x r) (orbit F x r') :=
            ha.right.right.right.symm.trans (e.trans hb.right.right.right)
          have same : Eq r r' := (Nat.lt_or_ge r r').elim
            (fun l => False.elim (different r r' l hb.left states))
            (fun g => (Nat.eq_or_lt_of_le g).elim (fun e => e.symm)
              (fun l => False.elim (different r' r l ha.left states.symm)))
          have total : Eq ((r.add (p.mul a)).add d) (r.add (p.mul b)) :=
            (congrArg (fun n : Nat => n.add d) ha.right.left).symm.trans
              (hb.right.left.trans (congrArg (fun n : Nat => n.add (p.mul b)) same.symm))
          have step : Eq ((p.mul a).add d) (p.mul b) :=
            Nat.add_left_cancel ((Nat.add_assoc r (p.mul a) d).symm.trans total)
          have less : Nat.lt a b := (Nat.lt_or_ge a b).elim (fun l => l) (fun g =>
            False.elim (Nat.lt_irrefl (p.mul b) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left p g)
              (Eq.subst (motive := Nat.lt (p.mul a)) step (Nat.lt_add_of_pos_right hd)))))
          And.intro
            (Nat.le_trans (Eq.subst (motive := Nat.le μ) same.symm (hb.right.right.left.elim
                (fun z => False.elim (Nat.not_lt_zero a (Eq.subst (motive := Nat.lt a) z less)))
                (fun l => l)))
              (Eq.subst (motive := Nat.le r) ha.right.left.symm (Nat.le_add_right r (p.mul a))))
            ((Nat.exists_eq_add_of_le (Nat.le_of_lt less)).elim (fun c hc =>
              Exists.intro c (Nat.add_left_cancel (step.trans
                ((congrArg p.mul hc).trans (Nat.mul_add p a c)))))))))))))
    (fun c => c.elim (fun z => congrArg (fun d : Nat => orbit F x (s.add d)) z.symm)
      (fun c => c.right.elim (fun k hk =>
        ((congrArg (fun d : Nat => orbit F x (s.add d)) hk).trans
          (orbit_add_mul h c.left k)).symm)))

/-- A property of numbers that can be decided up to `n` and holds at `n` has a least
instance. -/
theorem exists_least {P : Nat → Prop} (n : Nat) (h : P n)
    (dec : ∀ k, Nat.le k n → Or (P k) (Not (P k))) :
    Exists (fun m => And (Nat.le m n) (And (P m) (∀ k, Nat.lt k m → Not (P k)))) :=
  Arithmetic.strongInduction (P := fun n => P n → (∀ k, Nat.le k n → Or (P k) (Not (P k))) →
      Exists (fun m => And (Nat.le m n) (And (P m) (∀ k, Nat.lt k m → Not (P k)))))
    (fun n ih h dec =>
      have cases : ∀ k, Nat.le k n → Or (And (Nat.lt k n) (P k)) (Nat.lt k n → Not (P k)) :=
        fun k hk => (dec k hk).elim
          (fun p => (Nat.lt_or_ge k n).elim (fun l => Or.inl (And.intro l p))
            (fun g => Or.inr (fun l => False.elim (Nat.lt_irrefl k (Nat.lt_of_lt_of_le l g)))))
          (fun p => Or.inr (fun _ => p))
      (Pigeonhole.all_or_exists n cases).elim
        (fun none => Exists.intro n (And.intro (Nat.le_refl n) (And.intro h
          (fun k l => none k (Nat.le_of_lt l) l))))
        (fun found => found.elim (fun k hk =>
          (ih k hk.right.left hk.right.right (fun i hi => dec i (Nat.le_trans hi hk.left))).elim
            (fun m hm => Exists.intro m (And.intro (Nat.le_trans hm.left hk.left) hm.right)))))
    n h dec

/-- **The exact entry time and period.** If the equality of the states of an orbit can be decided
and the first `n + 1` states lie in a list of length `n`, there are `μ` and `p > 0` with
`μ + p ≤ n` that describe all coincidences of the orbit. -/
theorem exists_exact {S : Type u} (F : S → S) (x : S) (states : List S)
    (cover : ∀ t, Nat.le t states.length → List.Mem (orbit F x t) states)
    (dec : ∀ s t, Or (Eq (orbit F x s) (orbit F x t)) (Not (Eq (orbit F x s) (orbit F x t)))) :
    Exists (fun μ => Exists (fun p => And (Nat.lt Nat.zero p)
      (And (Nat.le (μ.add p) states.length) (Exact F x μ p)))) :=
  let Repeat := fun j : Nat => Exists (fun i => And (Nat.lt i j)
    (Eq (orbit F x i) (orbit F x j)))
  have decided : ∀ j, Or (Repeat j) (Not (Repeat j)) := fun j =>
    (Pigeonhole.all_or_exists (P := fun i => And (Nat.lt i j) (Eq (orbit F x i) (orbit F x j)))
      (Q := fun i => Not (And (Nat.lt i j) (Eq (orbit F x i) (orbit F x j)))) j
      (fun i _ => (Nat.lt_or_ge i j).elim
        (fun l => (dec i j).elim (fun e => Or.inl (And.intro l e))
          (fun ne => Or.inr (fun h => ne h.right)))
        (fun g => Or.inr (fun h => Nat.lt_irrefl i (Nat.lt_of_lt_of_le h.left g))))).elim
      (fun none => Or.inr (fun h => h.elim (fun i hi => none i (Nat.le_of_lt hi.left) hi)))
      (fun found => found.elim (fun i hi => Or.inl (Exists.intro i hi.right)))
  (Pigeonhole.exists_eq_of_mem states (orbit F x) cover).elim (fun i hi => hi.elim (fun j hj =>
    (exists_least (P := Repeat) j (Exists.intro i (And.intro hj.left hj.right.right))
      (fun k _ => decided k)).elim (fun _ hm => hm.right.left.elim (fun μ hμ =>
        (Nat.exists_eq_add_of_le (Nat.le_of_lt hμ.left)).elim (fun p hp =>
          have positive : Nat.lt Nat.zero p := Nat.pos_of_ne_zero (fun e =>
            Nat.ne_of_lt hμ.left (hp.trans (congrArg μ.add e)).symm)
          Exists.intro μ (Exists.intro p (And.intro positive (And.intro
            (Eq.subst (motive := fun n => Nat.le n states.length) hp
              (Nat.le_trans hm.left hj.right.left))
            (exact_of_first_return positive
              ((congrArg (orbit F x) hp.symm).trans hμ.right.symm)
              (fun a b l hb e => hm.right.right b
                (Eq.subst (motive := Nat.lt b) hp.symm hb)
                (Exists.intro a (And.intro l e))))))))))))

/-- The pair that describes all coincidences is least: if the orbit has a period `p' > 0` from
step `μ'` on, then `μ ≤ μ'` and `p` divides `p'`. -/
theorem least_of_exact {S : Type u} {F : S → S} {x : S} {μ p : Nat} (h : Exact F x μ p)
    {μ' p' : Nat} (hp : Nat.lt Nat.zero p')
    (periodic : Eq (orbit F x (μ'.add p')) (orbit F x μ')) :
    And (Nat.le μ μ') (Arithmetic.Dvd p p') :=
  ((h μ' p').mp periodic.symm).elim (fun z => False.elim (Nat.ne_of_gt hp z)) (fun c => c)

/-! ### The bound is attained -/

/-- The elements of `Fin n` with value below `m`. -/
def finBelow (n m : Nat) : Nat.le m n → List (Fin n) :=
  Nat.rec (motive := fun m => Nat.le m n → List (Fin n)) (fun _ => List.nil)
    (fun k rest h => List.cons (Fin.mk k h) (rest (Nat.le_of_lt h))) m

/-- All elements of `Fin n`. -/
def finAll (n : Nat) : List (Fin n) := finBelow n n (Nat.le_refl n)

/-- The list of all elements of `Fin n` has length `n`. -/
theorem length_finAll (n : Nat) : Eq (finAll n).length n :=
  Nat.rec (motive := fun m => ∀ h : Nat.le m n, Eq (finBelow n m h).length m) (fun _ => rfl)
    (fun _ ih h => congrArg Nat.succ (ih (Nat.le_of_lt h))) n (Nat.le_refl n)

/-- Every element of `Fin n` is in the list. -/
theorem mem_finAll {n : Nat} (i : Fin n) : List.Mem i (finAll n) :=
  Nat.rec (motive := fun m => ∀ h : Nat.le m n, Nat.lt i.val m → List.Mem i (finBelow n m h))
    (fun _ l => False.elim (Nat.not_lt_zero i.val l))
    (fun _ ih h l => List.mem_cons.mpr ((Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l)).elim
      (fun e => Or.inl (Fin.eq_of_val_eq e))
      (fun l => Or.inr (ih (Nat.le_of_lt h) l)))) n (Nat.le_refl n) i.isLt

/-- Count up to the last state of `Fin n`, then go to the state `μ`. -/
def countThenReturn {n : Nat} (μ : Fin n) (i : Fin n) : Fin n :=
  @dite (Fin n) (Nat.lt i.val.succ n) (Nat.decLt i.val.succ n)
    (fun h => Fin.mk i.val.succ h) (fun _ => μ)

private theorem countThenReturn_val {n : Nat} (μ : Fin n) (hn : Nat.lt Nat.zero n) (t : Nat) :
    Nat.lt t n → Eq (orbit (countThenReturn μ) (Fin.mk Nat.zero hn) t).val t :=
  Nat.rec (motive := fun t => Nat.lt t n →
      Eq (orbit (countThenReturn μ) (Fin.mk Nat.zero hn) t).val t) (fun _ => rfl)
    (fun t ih h =>
      let y := orbit (countThenReturn μ) (Fin.mk Nat.zero hn) t
      have value : Eq y.val t := ih (Nat.lt_of_succ_lt h)
      have small : Nat.lt y.val.succ n :=
        Eq.subst (motive := fun v : Nat => Nat.lt v.succ n) value.symm h
      (congrArg Fin.val (dite_eq_left small)).trans (congrArg Nat.succ value)) t

/-- **The bound `μ + p ≤ n` is attained for every entry time and every period.** For all `μ` and
`p > 0` there is a map on the `μ + p` elements of `Fin (μ + p)` and a start whose orbit has
exactly the entry time `μ` and the period `p`. -/
theorem exists_exact_of_sum (μ p : Nat) (hp : Nat.lt Nat.zero p) :
    Exists (fun F : Fin (μ.add p) → Fin (μ.add p) => Exists (fun x : Fin (μ.add p) =>
      Exact F x μ p)) :=
  let n := μ.add p
  have hμ : Nat.lt μ n := Nat.lt_add_of_pos_right hp
  have hn : Nat.lt Nat.zero n := Nat.lt_of_le_of_lt (Nat.zero_le μ) hμ
  let entry : Fin n := Fin.mk μ hμ
  let F := countThenReturn entry
  let x : Fin n := Fin.mk Nat.zero hn
  have value := countThenReturn_val entry hn
  have last : ∀ m : Nat, Eq n m.succ → Eq (orbit F x n) entry := fun m hm =>
    have lt : Nat.lt m n := Eq.subst (motive := Nat.lt m) hm.symm (Nat.lt_succ_self m)
    have full : Not (Nat.lt (orbit F x m).val.succ n) := fun l =>
      Nat.lt_irrefl n (Eq.subst (motive := fun v => Nat.lt v n)
        ((congrArg Nat.succ (value m lt)).trans hm.symm) l)
    (congrArg (orbit F x) hm).trans (dite_eq_right full)
  have back : Eq (orbit F x n) (orbit F x μ) :=
    (last n.pred (Nat.succ_pred_eq_of_pos hn).symm).trans (Fin.eq_of_val_eq (value μ hμ).symm)
  Exists.intro F (Exists.intro x (exact_of_first_return hp back
    (fun i j l hj e => Nat.ne_of_lt l ((value i (Nat.lt_trans l hj)).symm.trans
      ((congrArg Fin.val e).trans (value j hj))))))

end Omega.FiniteOrbit

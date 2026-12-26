/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Euclidean.ResidueWindow

/-!
Omega original.

Finite lists of natural numbers up to order: the number of occurrences of an entry, the
permutation relation, and the proof that two lists are permutations of each other exactly
when every number occurs equally often in both.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic.NatList

open Omega Omega.Arithmetic

/-! ### Occurrences -/

/-- The number of times `a` occurs in the list. -/
def count (a : Nat) (s : NatList) : Nat :=
  NatList.rec Nat.zero (fun head _ c => Bool.rec c c.succ (natEq a head)) s

/-- An entry equal to `a` in front raises the number of occurrences of `a` by one. -/
theorem count_cons_of_eq {a b : Nat} (h : Eq a b) (s : NatList) :
    Eq (count a (cons b s)) (count a s).succ :=
  natEq_cases a b (fun t => Eq (Bool.rec (motive := fun _ => Nat) (count a s) (count a s).succ t)
    (count a s).succ) (fun _ => rfl) (fun ne => False.elim (ne h))

/-- An entry different from `a` in front does not change the number of occurrences of `a`. -/
theorem count_cons_of_ne {a b : Nat} (h : Not (Eq a b)) (s : NatList) :
    Eq (count a (cons b s)) (count a s) :=
  natEq_cases a b (fun t => Eq (Bool.rec (motive := fun _ => Nat) (count a s) (count a s).succ t)
    (count a s)) (fun e => False.elim (h e)) (fun _ => rfl)

/-- Two natural numbers are equal or different. -/
theorem eq_or_ne (a b : Nat) : Or (Eq a b) (Not (Eq a b)) :=
  natEq_cases a b (fun _ => Or (Eq a b) (Not (Eq a b))) Or.inl Or.inr

/-- A number occurs in a list exactly when its number of occurrences is positive. -/
theorem count_pos_iff_mem (a : Nat) (s : NatList) : Iff (Nat.lt Nat.zero (count a s)) (Mem a s) :=
  NatList.rec (motive := fun s => Iff (Nat.lt Nat.zero (count a s)) (Mem a s))
    (Iff.intro (fun h => lt_irrefl Nat.zero h) (fun h => False.elim h))
    (fun head tail ih => (eq_or_ne a head).elim
      (fun e => Iff.intro (fun _ => Or.inl e) (fun _ =>
        Eq.subst (motive := Nat.lt Nat.zero) (count_cons_of_eq e tail).symm
          (Nat.succ_le_succ (Nat.zero_le _))))
      (fun ne => Eq.subst (motive := fun c => Iff (Nat.lt Nat.zero c) (Mem a (cons head tail)))
        (count_cons_of_ne ne tail).symm
        (Iff.intro (fun h => Or.inr (ih.mp h))
          (fun h => h.elim (fun e => False.elim (ne e)) ih.mpr)))) s

/-- A number that is not in the list occurs zero times. -/
theorem count_eq_zero_iff (a : Nat) (s : NatList) :
    Iff (Eq (count a s) Nat.zero) (Not (Mem a s)) :=
  Iff.intro (fun h m => ne_of_lt ((count_pos_iff_mem a s).mpr m) h.symm)
    (fun h => (eq_zero_or_pos (count a s)).elim (fun e => e)
      (fun p => False.elim (h ((count_pos_iff_mem a s).mp p))))

/-- Membership in a list of natural numbers is decided. -/
theorem mem_or_not_mem (a : Nat) (s : NatList) : Or (Mem a s) (Not (Mem a s)) :=
  (eq_zero_or_pos (count a s)).elim (fun h => Or.inr ((count_eq_zero_iff a s).mp h))
    (fun h => Or.inl ((count_pos_iff_mem a s).mp h))

/-- A list has no repeated entry exactly when every number occurs at most once. -/
theorem distinct_iff_count_le_one (s : NatList) :
    Iff (Distinct s) (∀ a, Nat.le (count a s) Nat.one) :=
  NatList.rec (motive := fun s => Iff (Distinct s) (∀ a, Nat.le (count a s) Nat.one))
    (Iff.intro (fun _ _ => Nat.zero_le Nat.one) (fun _ => True.intro))
    (fun head tail ih => Iff.intro
      (fun h a => (eq_or_ne a head).elim
        (fun e => Eq.subst (motive := fun c => Nat.le c Nat.one) (count_cons_of_eq e tail).symm
          (Nat.succ_le_succ (Eq.subst (motive := fun c => Nat.le c Nat.zero)
            ((count_eq_zero_iff a tail).mpr (fun m => h.left
              (Eq.subst (motive := fun x => Mem x tail) e m))).symm (Nat.le_refl Nat.zero))))
        (fun ne => Eq.subst (motive := fun c => Nat.le c Nat.one)
          (count_cons_of_ne ne tail).symm (ih.mp h.right a)))
      (fun h => And.intro
        ((count_eq_zero_iff head tail).mp (Nat.le_antisymm (Nat.le_of_succ_le_succ
          (Eq.subst (motive := fun c => Nat.le c Nat.one) (count_cons_of_eq rfl tail) (h head)))
          (Nat.zero_le _)))
        (ih.mpr (fun a => (eq_or_ne a head).elim
          (fun e => Nat.le_trans (Nat.le.step (Nat.le_refl _))
            (Eq.subst (motive := fun c => Nat.le c Nat.one) (count_cons_of_eq e tail) (h a)))
          (fun ne => Eq.subst (motive := fun c => Nat.le c Nat.one)
            (count_cons_of_ne ne tail) (h a)))))) s

/-! ### Permutations -/

/-- Two lists agree up to order: one arises from the other by swapping neighbours. -/
inductive Perm : NatList → NatList → Prop where
  | nil : Perm nil nil
  | cons (a : Nat) {s t : NatList} (h : Perm s t) : Perm (cons a s) (cons a t)
  | swap (a b : Nat) (s : NatList) : Perm (cons a (cons b s)) (cons b (cons a s))
  | trans {s t u : NatList} (h : Perm s t) (g : Perm t u) : Perm s u

/-- Every list agrees with itself up to order. -/
theorem Perm.refl (s : NatList) : Perm s s :=
  NatList.rec (motive := fun s => Perm s s) Perm.nil (fun a _ ih => Perm.cons a ih) s

/-- Agreement up to order is symmetric. -/
theorem Perm.symm {s t : NatList} (h : Perm s t) : Perm t s :=
  Perm.rec (motive := fun s t _ => Perm t s) Perm.nil (fun a _ _ _ ih => Perm.cons a ih)
    (fun a b s => Perm.swap b a s) (fun _ _ ih jh => Perm.trans jh ih) h

private theorem count_cons_congr (a b : Nat) {s t : NatList} (h : Eq (count a s) (count a t)) :
    Eq (count a (cons b s)) (count a (cons b t)) :=
  congrArg (fun c : Nat => Bool.rec (motive := fun _ => Nat) c c.succ (natEq a b)) h

private theorem count_swap (a b c : Nat) (s : NatList) :
    Eq (count a (cons b (cons c s))) (count a (cons c (cons b s))) :=
  let step := fun (t : Bool) (n : Nat) => Bool.rec (motive := fun _ => Nat) n n.succ t
  Bool.rec (motive := fun x => ∀ y, Eq (step x (step y (count a s))) (step y (step x (count a s))))
    (fun _ => rfl)
    (fun y => Bool.rec (motive := fun y => Eq (step Bool.true (step y (count a s)))
      (step y (step Bool.true (count a s)))) rfl rfl y) (natEq a b) (natEq a c)

/-- A permutation keeps the number of occurrences of every number. -/
theorem Perm.count_eq {s t : NatList} (h : Perm s t) (a : Nat) : Eq (count a s) (count a t) :=
  Perm.rec (motive := fun s t _ => Eq (count a s) (count a t)) rfl
    (fun b _ _ _ ih => count_cons_congr a b ih) (fun b c s => count_swap a b c s)
    (fun _ _ ih jh => ih.trans jh) h

/-- Any entry of a list can be moved to the front. -/
theorem exists_perm_cons_of_mem {a : Nat} {s : NatList} (h : Mem a s) :
    Exists (fun t => Perm s (cons a t)) :=
  NatList.rec (motive := fun s => Mem a s → Exists (fun t => Perm s (cons a t)))
    (fun h => False.elim h)
    (fun head tail ih h => h.elim
      (fun e => Exists.intro tail
        (Eq.subst (motive := fun x => Perm (cons head tail) (cons x tail)) e.symm (Perm.refl _)))
      (fun m => (ih m).elim (fun t ht => Exists.intro (cons head t)
        (Perm.trans (Perm.cons head ht) (Perm.swap head a t))))) s h

/-- Two lists agree up to order exactly when every number occurs equally often in both. -/
theorem perm_iff_count_eq (s t : NatList) :
    Iff (Perm s t) (∀ a, Eq (count a s) (count a t)) :=
  Iff.intro (fun h => h.count_eq)
    (NatList.rec (motive := fun s => ∀ t, (∀ a, Eq (count a s) (count a t)) → Perm s t)
      (fun t => NatList.rec (motive := fun t => (∀ a, Eq (count a nil) (count a t)) → Perm nil t)
        (fun _ => Perm.nil)
        (fun head tail _ h => False.elim (Nat.succ_ne_zero (count head tail)
          ((h head).trans (count_cons_of_eq rfl tail)).symm)) t)
      (fun head tail ih t h =>
        have found : Mem head t := (count_pos_iff_mem head t).mp
          (Eq.subst (motive := Nat.lt Nat.zero) ((count_cons_of_eq rfl tail).symm.trans (h head))
            (Nat.succ_le_succ (Nat.zero_le _)))
        (exists_perm_cons_of_mem found).elim (fun u hu =>
          Perm.trans (Perm.cons head (ih u (fun a =>
            have same : Eq (count a (cons head tail)) (count a (cons head u)) :=
              (h a).trans (hu.count_eq a)
            (eq_or_ne a head).elim
              (fun e => Nat.succ.inj ((count_cons_of_eq e tail).symm.trans
                (same.trans (count_cons_of_eq e u))))
              (fun ne => (count_cons_of_ne ne tail).symm.trans
                (same.trans (count_cons_of_ne ne u)))))) hu.symm)) s t)

/-- A permutation keeps the entries of a list. -/
theorem Perm.mem_iff {s t : NatList} (h : Perm s t) (a : Nat) : Iff (Mem a s) (Mem a t) :=
  Iff.intro
    (fun m => (count_pos_iff_mem a t).mp (Eq.subst (motive := Nat.lt Nat.zero) (h.count_eq a)
      ((count_pos_iff_mem a s).mpr m)))
    (fun m => (count_pos_iff_mem a s).mp (Eq.subst (motive := Nat.lt Nat.zero)
      (h.count_eq a).symm ((count_pos_iff_mem a t).mpr m)))

/-- A permutation of a list without repetitions has no repetitions. -/
theorem Perm.distinct {s t : NatList} (h : Perm s t) (hs : Distinct s) : Distinct t :=
  (distinct_iff_count_le_one t).mpr (fun a => Eq.subst (motive := fun c => Nat.le c Nat.one)
    (h.count_eq a) ((distinct_iff_count_le_one s).mp hs a))

/-- The product of a list does not depend on the order of its entries. -/
theorem Perm.prod_eq {s t : NatList} (h : Perm s t) : Eq s.prod t.prod :=
  Perm.rec (motive := fun s t _ => Eq s.prod t.prod) rfl
    (fun a _ _ _ ih => congrArg (Nat.mul a) ih)
    (fun a b s => (Nat.mul_assoc a b s.prod).symm.trans
      ((congrArg (fun x : Nat => x.mul s.prod) (Nat.mul_comm a b)).trans
        (Nat.mul_assoc b a s.prod)))
    (fun _ _ ih jh => ih.trans jh) h

/-- A permutation keeps the number of entries. -/
theorem Perm.length_eq {s t : NatList} (h : Perm s t) : Eq s.length t.length :=
  Perm.rec (motive := fun s t _ => Eq s.length t.length) rfl
    (fun _ _ _ _ ih => congrArg Nat.succ ih) (fun _ _ _ => rfl) (fun _ _ ih jh => ih.trans jh) h

/-- Two lists without repetitions agree up to order exactly when they have the same entries. -/
theorem distinct_perm_iff {s t : NatList} (hs : Distinct s) (ht : Distinct t) :
    Iff (Perm s t) (∀ a, Iff (Mem a s) (Mem a t)) :=
  Iff.intro (fun h => h.mem_iff)
    (fun h => (perm_iff_count_eq s t).mpr (fun a =>
      have one {u : NatList} (hu : Distinct u) (m : Mem a u) : Eq (count a u) Nat.one :=
        Nat.le_antisymm ((distinct_iff_count_le_one u).mp hu a) ((count_pos_iff_mem a u).mpr m)
      (mem_or_not_mem a s).elim
        (fun m => (one hs m).trans (one ht ((h a).mp m)).symm)
        (fun n => ((count_eq_zero_iff a s).mpr n).trans
          ((count_eq_zero_iff a t).mpr (fun m => n ((h a).mpr m))).symm)))

/-! ### Mapping over a list -/

/-- The list of the values of `f` at the entries. -/
def map (f : Nat → Nat) (s : NatList) : NatList :=
  NatList.rec NatList.nil (fun head _ tail => NatList.cons (f head) tail) s

/-- A permutation of the entries permutes the values of a function. -/
theorem Perm.map {s t : NatList} (h : Perm s t) (f : Nat → Nat) :
    Perm (NatList.map f s) (NatList.map f t) :=
  Perm.rec (motive := fun s t _ => Perm (NatList.map f s) (NatList.map f t)) Perm.nil
    (fun a _ _ _ ih => Perm.cons (f a) ih) (fun a b s => Perm.swap (f a) (f b) (NatList.map f s))
    (fun _ _ ih jh => Perm.trans ih jh) h

/-- The list of powers `p ^ k(p)` is the list of values of this function. -/
theorem powers_eq_map (s : NatList) (k : Nat → Nat) :
    Eq (powers s k) (map (fun p => Nat.pow p (k p)) s) := rfl

/-- The product of the values of a function is positive when all these values are. -/
theorem prod_map_pos {f : Nat → Nat} {s : NatList} (h : ∀ p, Mem p s → Nat.lt Nat.zero (f p)) :
    Nat.lt Nat.zero (map f s).prod :=
  NatList.rec (motive := fun s => (∀ p, Mem p s → Nat.lt Nat.zero (f p)) →
      Nat.lt Nat.zero (map f s).prod) (fun _ => Nat.le_refl Nat.one)
    (fun head _ ih h => mul_pos (h head (Or.inl rfl)) (ih (fun p m => h p (Or.inr m)))) s h

/-- The product of the values does not change when the function changes outside the list. -/
theorem prod_map_congr {f g : Nat → Nat} {s : NatList} (h : ∀ p, Mem p s → Eq (f p) (g p)) :
    Eq (map f s).prod (map g s).prod :=
  NatList.rec (motive := fun s => (∀ p, Mem p s → Eq (f p) (g p)) →
      Eq (map f s).prod (map g s).prod) (fun _ => rfl)
    (fun head _ ih h => Eq.map₂ Nat.mul (h head (Or.inl rfl))
      (ih (fun p m => h p (Or.inr m)))) s h

/-- Mapping every entry to itself does not change the list. -/
theorem map_id (s : NatList) : Eq (map (fun p => p) s) s :=
  NatList.rec (motive := fun s => Eq (map (fun p => p) s) s) rfl
    (fun head _ ih => congrArg (NatList.cons head) ih) s

end Omega.Arithmetic.NatList

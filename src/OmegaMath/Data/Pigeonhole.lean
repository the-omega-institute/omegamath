/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaInit.Data.List.Lemmas
public import OmegaMath.Data.Nat

/-!
Omega original.

The finite pigeonhole principle: more positions than boxes force two positions into one box.
No equality test on the boxes is used. The boxes are the entries of a list, and what it means
for a position to lie in a box is an arbitrary relation.
-/

noncomputable section

@[expose] public section

namespace Omega.Pigeonhole

open Omega

/-! ### The principle -/

/-- If each of the positions `0, …, m` satisfies `P` or `Q`, then all satisfy `Q`, or some
position satisfies `P`. -/
theorem all_or_exists {P Q : Nat → Prop} (m : Nat) (h : ∀ i, Nat.le i m → Or (P i) (Q i)) :
    Or (∀ i, Nat.le i m → Q i) (Exists (fun i => And (Nat.le i m) (P i))) :=
  Nat.rec (motive := fun m => (∀ i, Nat.le i m → Or (P i) (Q i)) →
      Or (∀ i, Nat.le i m → Q i) (Exists (fun i => And (Nat.le i m) (P i))))
    (fun h => (h Nat.zero (Nat.le_refl Nat.zero)).elim
      (fun p => Or.inr (Exists.intro Nat.zero (And.intro (Nat.le_refl Nat.zero) p)))
      (fun q => Or.inl (fun i hi =>
        Eq.subst (motive := Q) (Nat.le_antisymm hi (Nat.zero_le i)).symm q)))
    (fun m ih h => (ih (fun i hi => h i (Nat.le.step hi))).elim
      (fun all => (h m.succ (Nat.le_refl m.succ)).elim
        (fun p => Or.inr (Exists.intro m.succ (And.intro (Nat.le_refl m.succ) p)))
        (fun q => Or.inl (fun i hi => (Nat.eq_or_lt_of_le hi).elim
          (fun e => Eq.subst (motive := Q) e.symm q)
          (fun l => all i (Nat.le_of_lt_succ l)))))
      (fun found => found.elim (fun i hi =>
        Or.inr (Exists.intro i (And.intro (Nat.le.step hi.left) hi.right))))) m h

/-- The conclusion of the principle: two positions `i < j ≤ n` share an entry of the list. -/
private def Shared {B : Type u} (xs : List B) (R : Nat → B → Prop) (n : Nat) : Prop :=
  Exists (fun i => Exists (fun j => Exists (fun b => And (Nat.lt i j) (And (Nat.le j n)
    (And (List.Mem b xs) (And (R i b) (R j b)))))))

/-- Leave out position `i` and close the gap. -/
private def skip {B : Type u} (R : Nat → B → Prop) (i k : Nat) (b : B) : Prop :=
  Or (And (Nat.lt k i) (R k b)) (And (Nat.le i k) (R k.succ b))

private theorem shared_of_skip {B : Type u} {xs : List B} {R : Nat → B → Prop} {i n : Nat} (c : B)
    (h : Shared xs (skip R i) n) : Shared (List.cons c xs) R n.succ :=
  h.elim (fun k hk => hk.elim (fun l hl => hl.elim (fun b hb =>
    have hkl := hb.left
    have hln := hb.right.left
    let found := fun (k' l' : Nat) (lt : Nat.lt k' l') (le : Nat.le l' n.succ) (p : R k' b)
        (q : R l' b) => (Exists.intro k' (Exists.intro l' (Exists.intro b (And.intro lt
      (And.intro le (And.intro (List.Mem.tail c hb.right.right.left) (And.intro p q)))))) :
        Shared (List.cons c xs) R n.succ)
    hb.right.right.right.left.elim
      (fun p => hb.right.right.right.right.elim
        (fun q => found k l hkl (Nat.le.step hln) p.right q.right)
        (fun q => found k l.succ (Nat.le.step hkl) (Nat.succ_le_succ hln) p.right q.right))
      (fun p => hb.right.right.right.right.elim
        (fun q => False.elim (Nat.lt_irrefl k
          (Nat.lt_of_lt_of_le (Nat.lt_trans hkl q.left) p.left)))
        (fun q => found k.succ l.succ (Nat.succ_le_succ hkl) (Nat.succ_le_succ hln)
          p.right q.right)))))

/-- **Pigeonhole principle for a relation.** If each of the positions `0, …, n` is related to
some entry of a list of length `n`, then two different positions are related to the same entry. -/
theorem exists_shared {B : Type u} (xs : List B) (R : Nat → B → Prop)
    (cover : ∀ i, Nat.le i xs.length → Exists (fun b => And (List.Mem b xs) (R i b))) :
    Exists (fun i => Exists (fun j => Exists (fun b => And (Nat.lt i j)
      (And (Nat.le j xs.length) (And (List.Mem b xs) (And (R i b) (R j b))))))) :=
  List.rec (motive := fun xs => ∀ R : Nat → B → Prop,
      (∀ i, Nat.le i xs.length → Exists (fun b => And (List.Mem b xs) (R i b))) →
      Shared xs R xs.length)
    (fun _ cover => (cover Nat.zero (Nat.le_refl Nat.zero)).elim
      (fun _ h => False.elim (List.not_mem_nil h.left)))
    (fun c xs ih R cover =>
      let n := xs.length
      let rest := fun i => Exists (fun b => And (List.Mem b xs) (R i b))
      have split : ∀ i, Nat.le i n.succ → Or (R i c) (rest i) := fun i hi =>
        (cover i hi).elim (fun b hb => (List.eq_or_mem_of_mem_cons hb.left).elim
          (fun e => Or.inl (Eq.subst (motive := R i) e hb.right))
          (fun m => Or.inr (Exists.intro b (And.intro m hb.right))))
      let widen : Shared xs R n → Shared (List.cons c xs) R n.succ := fun h =>
        h.elim (fun i hi => hi.elim (fun j hj => hj.elim (fun b hb =>
          Exists.intro i (Exists.intro j (Exists.intro b (And.intro hb.left
            (And.intro (Nat.le.step hb.right.left)
              (And.intro (List.Mem.tail c hb.right.right.left) hb.right.right.right))))))))
      (all_or_exists n.succ split).elim
        (fun all => widen (ih R (fun i hi => all i (Nat.le.step hi))))
        (fun found => found.elim (fun i hi =>
          have others : ∀ k, Nat.le k n.succ → Or (And (Not (Eq k i)) (R k c))
              (Or (Eq k i) (rest k)) := fun k hk => (split k hk).elim
            (fun p => (Nat.lt_or_ge k i).elim
              (fun l => Or.inl (And.intro (Nat.ne_of_lt l) p))
              (fun g => (Nat.eq_or_lt_of_le g).elim (fun e => Or.inr (Or.inl e.symm))
                (fun l => Or.inl (And.intro (Nat.ne_of_gt l) p))))
            (fun q => Or.inr (Or.inr q))
          (all_or_exists n.succ others).elim
            (fun all => shared_of_skip c (ih (skip R i) (fun k hk =>
              (Nat.lt_or_ge k i).elim
                (fun l => (all k (Nat.le.step hk)).elim
                  (fun e => False.elim (Nat.ne_of_lt l e))
                  (fun q => q.elim (fun b hb => Exists.intro b
                    (And.intro hb.left (Or.inl (And.intro l hb.right))))))
                (fun g => (all k.succ (Nat.succ_le_succ hk)).elim
                  (fun e => False.elim (Nat.lt_irrefl k
                    (Eq.subst (motive := fun t => Nat.le t k) e.symm g)))
                  (fun q => q.elim (fun b hb => Exists.intro b
                    (And.intro hb.left (Or.inr (And.intro g hb.right)))))))))
            (fun other => other.elim (fun k hk =>
              let pair := fun (x y : Nat) (l : Nat.lt x y) (hy : Nat.le y n.succ)
                  (p : R x c) (q : R y c) => (Exists.intro x (Exists.intro y (Exists.intro c
                (And.intro l (And.intro hy (And.intro (List.Mem.head xs) (And.intro p q)))))) :
                  Shared (List.cons c xs) R n.succ)
              (Nat.lt_or_ge k i).elim
                (fun l => pair k i l hi.left hk.right.right hi.right)
                (fun g => pair i k (Nat.lt_of_le_of_ne g (fun e => hk.right.left e.symm))
                  hk.left hi.right hk.right.right))))))
    xs R cover

/-- **Finite pigeonhole principle.** A function that sends the positions `0, …, n` into a list
of length `n` takes one value at two positions `i < j`. -/
theorem exists_eq_of_mem {A : Type u} (xs : List A) (f : Nat → A)
    (h : ∀ i, Nat.le i xs.length → List.Mem (f i) xs) :
    Exists (fun i => Exists (fun j => And (Nat.lt i j)
      (And (Nat.le j xs.length) (Eq (f i) (f j))))) :=
  (exists_shared xs (fun i b => Eq (f i) b)
    (fun i hi => Exists.intro (f i) (And.intro (h i hi) rfl))).elim
    (fun i hi => hi.elim (fun j hj => hj.elim (fun _ hb => Exists.intro i (Exists.intro j
      (And.intro hb.left (And.intro hb.right.left
        (hb.right.right.right.left.trans hb.right.right.right.right.symm)))))))

/-! ### Counting -/

/-- If `m` positions carry pairwise different values that all lie in a list, then `m` is at most
the length of the list. -/
theorem le_length_of_injective {A : Type u} (xs : List A) (f : Nat → A) (m : Nat)
    (h : ∀ i, Nat.lt i m → List.Mem (f i) xs)
    (different : ∀ i j, Nat.lt i j → Nat.lt j m → Not (Eq (f i) (f j))) :
    Nat.le m xs.length :=
  (Nat.lt_or_ge xs.length m).elim
    (fun l => (exists_eq_of_mem xs f (fun i hi => h i (Nat.lt_of_le_of_lt hi l))).elim
      (fun i hi => hi.elim (fun j hj => False.elim
        (different i j hj.left (Nat.lt_of_le_of_lt hj.right.left l) hj.right.right))))
    (fun g => g)

/-- The entries of a list are pairwise unrelated: no entry is related to a later one. -/
def PairwiseNot {A : Type u} (E : A → A → Prop) (xs : List A) : Prop :=
  List.rec (motive := fun _ => Prop) True
    (fun a rest ih => And (∀ b, List.Mem b rest → Not (E a b)) ih) xs

/-- Entry `i` of a list is `a`. -/
def IsEntry {A : Type u} (a : A) (xs : List A) : Nat → Prop :=
  List.rec (motive := fun _ => Nat → Prop) (fun _ => False)
    (fun b _ ih i => Nat.rec (motive := fun _ => Prop) (Eq a b) (fun k _ => ih k) i) xs

/-- Every position below the length carries an entry of the list. -/
theorem exists_isEntry {A : Type u} (xs : List A) :
    ∀ i, Nat.lt i xs.length → Exists (fun a => And (List.Mem a xs) (IsEntry a xs i)) :=
  List.rec (motive := fun xs => ∀ i, Nat.lt i xs.length →
      Exists (fun a => And (List.Mem a xs) (IsEntry a xs i)))
    (fun i h => False.elim (Nat.not_lt_zero i h))
    (fun b xs ih i => Nat.rec (motive := fun i => Nat.lt i xs.length.succ →
        Exists (fun a => And (List.Mem a (List.cons b xs)) (IsEntry a (List.cons b xs) i)))
      (fun _ => Exists.intro b (And.intro (List.Mem.head xs) rfl))
      (fun k _ h => (ih k (Nat.le_of_succ_le_succ h)).elim (fun a ha =>
        Exists.intro a (And.intro (List.Mem.tail b ha.left) ha.right))) i) xs

/-- What stands at a position of a list is a member of the list. -/
theorem mem_of_isEntry {A : Type u} {a : A} (xs : List A) :
    ∀ i, IsEntry a xs i → List.Mem a xs :=
  List.rec (motive := fun xs => ∀ i, IsEntry a xs i → List.Mem a xs)
    (fun _ h => False.elim h)
    (fun b xs ih i => Nat.rec (motive := fun i => IsEntry a (List.cons b xs) i →
        List.Mem a (List.cons b xs))
      (fun e => List.mem_cons.mpr (Or.inl e)) (fun k _ h => List.Mem.tail b (ih k h)) i) xs

/-- In a list with pairwise unrelated entries, an earlier entry is not related to a later one. -/
theorem not_rel_of_pairwiseNot {A : Type u} {E : A → A → Prop} {a b : A} (xs : List A) :
    PairwiseNot E xs → ∀ i j, Nat.lt i j → IsEntry a xs i → IsEntry b xs j → Not (E a b) :=
  List.rec (motive := fun xs => PairwiseNot E xs →
      ∀ i j, Nat.lt i j → IsEntry a xs i → IsEntry b xs j → Not (E a b))
    (fun _ _ _ _ h => False.elim h)
    (fun c xs ih h i j => Nat.rec (motive := fun j => Nat.lt i j → IsEntry a (List.cons c xs) i →
        IsEntry b (List.cons c xs) j → Not (E a b))
      (fun l => False.elim (Nat.not_lt_zero i l))
      (fun j _ => Nat.rec (motive := fun i => Nat.lt i j.succ → IsEntry a (List.cons c xs) i →
          IsEntry b (List.cons c xs) j.succ → Not (E a b))
        (fun _ ha hb => Eq.subst (motive := fun x => Not (E x b)) (Eq.symm ha)
          (h.left b (mem_of_isEntry xs j hb)))
        (fun i _ l ha hb => ih h.right i j (Nat.le_of_succ_le_succ l) ha hb) i) j) xs

/-- **Counting modulo a relation.** If the entries of one list are pairwise unrelated and each of
them is related to an entry of a second list, then the first list is at most as long as the
second. Of the relation it is only required that two elements with a common partner are related,
which every symmetric and transitive relation satisfies. -/
theorem length_le_of_pairwiseNot {A : Type u} {E : A → A → Prop}
    (common : ∀ a b c, E a c → E b c → E a b)
    {xs ys : List A} (different : PairwiseNot E xs)
    (cover : ∀ a, List.Mem a xs → Exists (fun b => And (List.Mem b ys) (E a b))) :
    Nat.le xs.length ys.length :=
  (Nat.lt_or_ge ys.length xs.length).elim
    (fun l => (exists_shared ys (fun i b => Exists (fun a => And (IsEntry a xs i) (E a b)))
      (fun i hi => (exists_isEntry xs i (Nat.lt_of_le_of_lt hi l)).elim (fun a ha =>
        (cover a ha.left).elim (fun b hb => Exists.intro b (And.intro hb.left
          (Exists.intro a (And.intro ha.right hb.right))))))).elim
      (fun i hi => hi.elim (fun j hj => hj.elim (fun _ hb =>
        hb.right.right.right.left.elim (fun _ ha => hb.right.right.right.right.elim (fun _ hc =>
          False.elim (not_rel_of_pairwiseNot xs different i j hb.left ha.left hc.left
            (common _ _ _ ha.right hc.right))))))))
    (fun g => g)

/-- **The number of elements does not depend on the enumeration.** Two lists with pairwise
unrelated entries, each covered by the other up to the relation, have the same length. -/
theorem length_eq_of_pairwiseNot {A : Type u} {E : A → A → Prop}
    (common : ∀ a b c, E a c → E b c → E a b)
    {xs ys : List A} (hx : PairwiseNot E xs) (hy : PairwiseNot E ys)
    (cx : ∀ a, List.Mem a xs → Exists (fun b => And (List.Mem b ys) (E a b)))
    (cy : ∀ b, List.Mem b ys → Exists (fun a => And (List.Mem a xs) (E b a))) :
    Eq xs.length ys.length :=
  Nat.le_antisymm (length_le_of_pairwiseNot common hx cx)
    (length_le_of_pairwiseNot common hy cy)

/-! ### Sharpness -/

/-- The numbers `n - 1, …, 1, 0`. -/
def below (n : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) List.nil (fun k rest => List.cons k rest) n

/-- There are `n` numbers below `n` in the list. -/
theorem length_below (n : Nat) : Eq (below n).length n :=
  Nat.rec (motive := fun n => Eq (below n).length n) rfl (fun _ ih => congrArg Nat.succ ih) n

/-- The list contains exactly the numbers below `n`. -/
theorem mem_below {n i : Nat} : Iff (List.Mem i (below n)) (Nat.lt i n) :=
  Nat.rec (motive := fun n => Iff (List.Mem i (below n)) (Nat.lt i n))
    (Iff.intro (fun h => False.elim (List.not_mem_nil h))
      (fun h => False.elim (Nat.not_lt_zero i h)))
    (fun n ih => Iff.intro
      (fun h => (List.eq_or_mem_of_mem_cons h).elim
        (fun e => Eq.subst (motive := fun x => Nat.lt x n.succ) e.symm (Nat.lt_succ_self n))
        (fun m => Nat.le.step (ih.mp m)))
      (fun h => List.mem_cons.mpr ((Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h)).elim Or.inl
        (fun l => Or.inr (ih.mpr l))))) n

/-- The number of positions in the pigeonhole principle cannot be lowered: for every `n` the `n`
positions `0, …, n - 1` can be sent injectively into a list of length `n`. -/
theorem exists_injective_into_length (n : Nat) :
    Exists (fun xs : List Nat => Exists (fun f : Nat → Nat => And (Eq xs.length n)
      (And (∀ i, Nat.lt i n → List.Mem (f i) xs)
        (∀ i j, Nat.lt i j → Nat.lt j n → Not (Eq (f i) (f j)))))) :=
  Exists.intro (below n) (Exists.intro (fun i => i) (And.intro (length_below n)
    (And.intro (fun _ h => mem_below.mpr h) (fun _ _ l _ => Nat.ne_of_lt l))))

end Omega.Pigeonhole

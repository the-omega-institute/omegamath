/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Algebra.ClosedWord.Basic
public import OmegaMath.Data.Finite.Count
public import OmegaInit.Data.List.Pairwise
public import OmegaInit.Data.List.Notation
public import OmegaInit.RCases

/-!
Explicit cardinality witnesses for the existing affine points and words.
The lists are complete and contain no repeated entries. Their proofs avoid
the axiom dependencies of the official backend's general counting lemmas.
No new field, point, word or affine operation is introduced.
-/

set_option genInjectivity false
set_option warningAsError true
set_option maxRecDepth 8192

noncomputable section
@[expose] public section

namespace Omega.ClosedWord.AxiomFree

private noncomputable instance : DecidableEq F4 := F4.decEq

/-- The canonical field elements in their usual code order. -/
noncomputable def f4Elements : List F4 := (Omega.List.cons (.zero) ((Omega.List.cons (.one)
    ((Omega.List.cons (.two) ((Omega.List.cons (.three) (Omega.List.nil))))))))

theorem f4Elements_complete (a : F4) : (Omega.Membership.mem (f4Elements) (a)) := by
  cases a with
  | zero => exact .head _
  | one => exact .tail _ (.head _)
  | two => exact .tail _ (.tail _ (.head _))
  | three => exact .tail _ (.tail _ (.tail _ (.head _)))

theorem f4Elements_nodup : f4Elements.Nodup := by exact Omega.of_decide_eq_true rfl

private theorem map_member {A B : Type} (f : A → B) {a : A} {xs : List A} (h :
    (Omega.Membership.mem (xs) (a))) :
    (Omega.Membership.mem (xs.map f) (f a)) := by
  induction h with
  | head xs => exact .head _
  | tail b h ih => exact .tail _ ih

private theorem flat_member {A B : Type} (f : A → List B) {a : A} {b : B} {xs : List A}
    (ha : (Omega.Membership.mem (xs) (a))) (hb : (Omega.Membership.mem (f a) (b))) :
        (Omega.Membership.mem (xs.flatMap f) (b)) := by
  induction ha with
  | head xs => exact List.mem_append_left (xs.flatMap f) hb
  | tail z h ih => exact List.mem_append_right (f z) ih

private theorem map_preimage {A B : Type} (f : A → B) {xs : List A} {b : B}
    (h : (Omega.Membership.mem (xs.map f) (b))) : (Omega.Exists (fun a => (Omega.And
        ((Omega.Membership.mem (xs) (a))) ((Omega.Eq (f a) (b)))))) := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a xs ih =>
    cases h with
    | head _ => exact ⟨a,.head _,rfl⟩
    | tail _ h =>
      obtain ⟨c,hc,he⟩ := ih h
      exact ⟨c,.tail _ hc,he⟩

private theorem append_member_cases {A : Type} {xs ys : List A} {a : A}
    (h : (Omega.Membership.mem ((Omega.List.append (xs) (ys))) (a))) : (Omega.Or
        ((Omega.Membership.mem (xs) (a))) ((Omega.Membership.mem (ys) (a)))) := by
  induction xs with
  | nil => exact .inr h
  | cons b xs ih =>
    cases h with
    | head _ => exact .inl (.head _)
    | tail _ h =>
      cases ih h with
      | inl h => exact .inl (.tail _ h)
      | inr h => exact .inr h

private theorem flat_preimage {A B : Type} (f : A → List B) {xs : List A} {b : B}
    (h : (Omega.Membership.mem (xs.flatMap f) (b))) : (Omega.Exists (fun a => (Omega.And
        ((Omega.Membership.mem (xs) (a))) ((Omega.Membership.mem (f a) (b)))))) := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a xs ih =>
    cases append_member_cases h with
    | inl h => exact ⟨a,.head _,h⟩
    | inr h =>
      obtain ⟨c,hc,he⟩ := ih h
      exact ⟨c,.tail _ hc,he⟩

private theorem append_nodup {A : Type} (xs ys : List A) (hx : xs.Nodup) (hy : ys.Nodup)
    (separate : ∀ a, (Omega.Membership.mem (xs) (a)) → ∀ b, (Omega.Membership.mem (ys) (b)) →
        (Omega.Ne (a) (b))) : ((Omega.List.append (xs) (ys))).Nodup := by
  induction hx with
  | nil => exact hy
  | @cons a xs hhead htail ih =>
    apply List.Pairwise.cons
    next =>
      intro b hb
      cases append_member_cases hb with
      | inl hb => exact hhead b hb
      | inr hb => exact separate a (.head _) b hb
    next =>
      exact ih (fun a ha b hb => separate a (.tail _ ha) b hb)

private theorem map_nodup {A B : Type} (f : A → B) (xs : List A) (h : xs.Nodup)
    (inj : ∀ a b, (Omega.Eq (f a) (f b)) → (Omega.Eq (a) (b))) : (xs.map f).Nodup := by
  induction h with
  | nil => exact .nil
  | @cons a xs hhead htail ih =>
    apply List.Pairwise.cons
    next =>
      intro b hb he
      obtain ⟨c,hc,hce⟩ := map_preimage f hb
      exact hhead c hc (inj a c (he.trans hce.symm))
    next =>
      exact ih

private theorem flatMap_nodup {A B : Type} (f : A → List B) (xs : List A) (h : xs.Nodup)
    (each : ∀ a, (f a).Nodup)
    (sep : ∀ a b, (Omega.Ne (a) (b)) → ∀ x, (Omega.Membership.mem (f a) (x)) → ∀ y,
        (Omega.Membership.mem (f b) (y)) → (Omega.Ne (x) (y))) :
    (xs.flatMap f).Nodup := by
  induction h with
  | nil => exact .nil
  | @cons a xs hhead htail ih =>
    apply append_nodup (f a) (xs.flatMap f) (each a) ih
    intro x hx y hy he
    obtain ⟨b,hb,hyb⟩ := flat_preimage f hy
    exact sep a b (hhead b hb) x hx y hyb he

private theorem nodup_pairwiseNot {A : Type} (xs : List A) (h : xs.Nodup) :
    Pigeonhole.PairwiseNot Eq xs := by
  induction h with
  | nil => exact True.intro
  | @cons a xs hh ht ih => exact ⟨hh,ih⟩

private theorem map_length {A B : Type} (f : A → B) (xs : List A) :
    (Omega.Eq ((xs.map f).length) (xs.length)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg Nat.succ ih

private theorem add_step_left (n m : Nat) :
    Omega.Eq (Omega.Nat.add (Omega.Nat.add n 1) m)
      (Omega.Nat.add (Omega.Nat.add n m) 1) := Nat.succ_add n m

private theorem mul_step_left (n m : Nat) :
    Omega.Eq (Omega.Nat.mul (Omega.Nat.add n 1) m)
      (Omega.Nat.add (Omega.Nat.mul n m) m) := Nat.succ_mul n m

private theorem canonical_add_comm (n m : Nat) :
    Omega.Eq (Omega.Nat.add n m) (Omega.Nat.add m n) := Nat.add_comm n m

private theorem append_length {A : Type} (xs ys : List A) :
    (Omega.Eq (((Omega.List.append (xs) (ys))).length) ((Omega.Nat.add (xs.length) (ys.length))))
        := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons a xs ih =>
    change (Omega.Eq ((Omega.Nat.add (((Omega.List.append (xs) (ys))).length) (1)))
        ((Omega.Nat.add (((Omega.Nat.add (xs.length) (1)))) (ys.length))))
    rw [ih,add_step_left]

private theorem flatMap_constant_length {A B : Type} (f : A → List B) (xs : List A)
    (k : Nat) (h : ∀ a, (Omega.Eq ((f a).length) (k))) : (Omega.Eq ((xs.flatMap f).length)
        ((Omega.Nat.mul (xs.length) (k)))) := by
  induction xs with
  | nil => exact (Nat.zero_mul k).symm
  | cons a xs ih =>
    change (Omega.Eq (((Omega.List.append (f a) (xs.flatMap f))).length) ((Omega.Nat.mul
        (((Omega.Nat.add (xs.length) (1)))) (k))))
    rw [append_length,h a,ih,mul_step_left,canonical_add_comm]

/-- All points of the existing three-axis affine carrier. -/
noncomputable def points : List Point := f4Elements.flatMap fun a =>
  f4Elements.flatMap fun b => f4Elements.map fun c => ⟨a,b,c⟩

theorem points_complete (p : Point) : (Omega.Membership.mem (points) (p)) :=
  flat_member _ (f4Elements_complete p.first)
    (flat_member _ (f4Elements_complete p.second)
      (map_member (Point.mk p.first p.second) (f4Elements_complete p.third)))

theorem points_nodup : points.Nodup := by
  apply flatMap_nodup _ f4Elements f4Elements_nodup
  next =>
    intro a
    apply flatMap_nodup _ f4Elements f4Elements_nodup
    next =>
      intro b
      apply map_nodup _ f4Elements f4Elements_nodup
      intro c d h
      exact congrArg Point.third h
    next =>
      intro b c hbc p hp q hq he
      obtain ⟨u,hu,hue⟩ := map_preimage _ hp
      obtain ⟨v,hv,hve⟩ := map_preimage _ hq
      exact hbc (congrArg Point.second (hue.trans (he.trans hve.symm)))
  next =>
    intro a b hab p hp q hq he
    obtain ⟨c,hc,hpc⟩ := flat_preimage _ hp
    obtain ⟨u,hu,hue⟩ := map_preimage _ hpc
    obtain ⟨d,hd,hqd⟩ := flat_preimage _ hq
    obtain ⟨v,hv,hve⟩ := map_preimage _ hqd
    exact hab (congrArg Point.first (hue.trans (he.trans hve.symm)))

theorem points_length : (Omega.Eq (points.length) (64)) := rfl

/-- A zero-axiom witness for the 64 canonical affine points. -/
theorem point_hasCard : FiniteCount.HasCard (Eq (α := Point)) 64 :=
  ⟨points, ⟨fun _ _ => True.intro, nodup_pairwiseNot points points_nodup,
    fun p _ => ⟨p, points_complete p, rfl⟩⟩, points_length⟩

/-- All words of the existing affine monoid, indexed by multiplier and shift. -/
noncomputable def words : List Word := points.flatMap fun a => points.map (Word.mk a)

theorem words_complete (w : Word) : (Omega.Membership.mem (words) (w)) :=
  flat_member _ (points_complete w.mult)
    (map_member (Word.mk w.mult) (points_complete w.shift))

theorem words_nodup : words.Nodup := by
  apply flatMap_nodup _ points points_nodup
  next =>
    intro a
    apply map_nodup _ points points_nodup
    intro p q he
    exact congrArg Word.shift he
  next =>
    intro a b hab p hp q hq he
    obtain ⟨u,hu,hue⟩ := map_preimage _ hp
    obtain ⟨v,hv,hve⟩ := map_preimage _ hq
    exact hab (congrArg Word.mult (hue.trans (he.trans hve.symm)))

theorem words_length : (Omega.Eq (words.length) (4096)) := by
  change (Omega.Eq ((points.flatMap _).length) (4096))
  rw [flatMap_constant_length _ points 64]
  next =>
    rw [points_length]
  next =>
    intro a
    exact (map_length _ points).trans points_length

/-- A zero-axiom witness for the 4096 canonical affine words. -/
theorem word_hasCard : FiniteCount.HasCard (Eq (α := Word)) 4096 :=
  ⟨words, ⟨fun _ _ => True.intro, nodup_pairwiseNot words words_nodup,
    fun w _ => ⟨w, words_complete w, rfl⟩⟩, words_length⟩

end Omega.ClosedWord.AxiomFree

/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Finite.Orbit
public import OmegaMath.Data.Finite.Product

/-!
Omega original.

Closed walks of a relation, counted modulo a number. A closed walk with `l` steps is a list of
`l` vertices, each related to the next and the last to the first. For a prime `l`, turning the
walk by one step shows that the number of closed walks of length `l` is congruent to the number
of loops: the trace of the `l`-th power of a 0-1 matrix is congruent to its trace. If the number
of two-step walks between any two vertices is divisible by `k`, so is the number of closed walks
of every length from two on.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWalks

open Omega Omega.FiniteCount Omega.Arithmetic
open Omega.FiniteOrbit (orbit orbit_succ_start)

variable {A : Type u}

/-- The vertices `xs` lead from `x` to `y`: every vertex of the sequence `x`, `xs`, `y` is related
by `T` to the next one. -/
def Path {A : Type u} (T : A → A → Prop) (x : A) (xs : List A) (y : A) : Prop :=
  List.rec (motive := fun _ => A → Prop) (fun x => T x y)
    (fun z _ rest x => And (T x z) (rest z)) xs x

/-- Every vertex of the list is related by `T` to the next one, and the last to the first. -/
def Closed {A : Type u} (T : A → A → Prop) (xs : List A) : Prop :=
  List.rec (motive := fun _ => Prop) True (fun x xs _ => Path T x xs x) xs

/-- The list is a closed walk of `T` with `l` steps. -/
def IsClosedWalk {A : Type u} (T : A → A → Prop) (l : Nat) (xs : List A) : Prop :=
  And (Eq xs.length l) (Closed T xs)

/-! ### Turning a closed walk by one step -/

/-- Move the first entry of a list to its end. -/
private def rotate {A : Type u} (xs : List A) : List A :=
  List.rec (motive := fun _ => List A) .nil (fun x xs _ => List.append xs (.cons x .nil)) xs

private theorem length_rotate : (xs : List A) → Eq (rotate xs).length xs.length
  | .nil => rfl
  | .cons _ _ => List.length_append

private theorem orbit_rotate_append : (xs ys : List A) →
    Eq (orbit rotate (List.append xs ys) xs.length) (List.append ys xs)
  | .nil, ys => (List.append_nil ys).symm
  | .cons x xs, ys =>
    (orbit_succ_start rotate (.cons x (List.append xs ys)) xs.length).symm.trans
      ((congrArg (fun t => orbit rotate t xs.length) (List.append_assoc xs ys (.cons x .nil))).trans
        ((orbit_rotate_append xs (List.append ys (.cons x .nil))).trans
          (List.append_assoc ys (.cons x .nil) xs)))

private theorem orbit_rotate {l : Nat} {xs : List A} (h : Eq xs.length l) :
    Eq (orbit rotate xs l) xs :=
  Eq.subst (motive := fun t => Eq (orbit rotate xs t) xs) h
    ((congrArg (fun t => orbit rotate t xs.length) (List.append_nil xs).symm).trans
      (orbit_rotate_append xs .nil))

private theorem path_snoc {T : A → A → Prop} {x y : A} : (zs : List A) → (a : A) →
    Path T a zs x → T x y → Path T a (List.append zs (.cons x .nil)) y
  | .nil, _, h, t => ⟨h, t⟩
  | .cons w zs, _, h, t => ⟨h.left, path_snoc zs w h.right t⟩

private theorem closed_rotate {T : A → A → Prop} : (xs : List A) → Closed T xs →
    Closed T (rotate xs)
  | .nil, h => h
  | .cons _ .nil, h => h
  | .cons _ (.cons z zs), h => path_snoc zs z h.right h.left

private theorem cons_inj {x y : A} {xs ys : List A} (h : Eq (List.cons x xs) (List.cons y ys)) :
    And (Eq x y) (Eq xs ys) :=
  Eq.subst (motive := fun t : List A => List.rec (motive := fun _ => Prop) False
    (fun y ys _ => And (Eq x y) (Eq xs ys)) t) h ⟨rfl, rfl⟩

private theorem constant_of_rotate {x : A} : (xs : List A) →
    Eq (List.append xs (.cons x .nil)) (.cons x xs) → Eq xs (List.replicate xs.length x)
  | .nil, _ => rfl
  | .cons _ xs, h =>
    have e := cons_inj h
    have rest : Eq (List.append xs (.cons x .nil)) (.cons x xs) :=
      e.right.trans (congrArg (fun t => List.cons t xs) e.left)
    (congrArg (fun t => List.cons t xs) e.left).trans
      (congrArg (List.cons x) (constant_of_rotate xs rest))

private theorem rotate_constant (x : A) : (n : Nat) →
    Eq (List.append (List.replicate n x) (.cons x .nil)) (.cons x (List.replicate n x))
  | .zero => rfl
  | .succ n => congrArg (List.cons x) (rotate_constant x n)

private theorem path_constant {T : A → A → Prop} {x : A} : (n : Nat) →
    Iff (Path T x (List.replicate n x) x) (T x x)
  | .zero => Iff.rfl
  | .succ n => ⟨fun h => h.left, fun h => ⟨h, (path_constant n).mpr h⟩⟩

private theorem length_constant (x : A) : (n : Nat) → Eq (List.replicate n x).length n
  | .zero => rfl
  | .succ n => congrArg Nat.succ (length_constant x n)

/-- **Closed walks and loops modulo a prime.** For a prime `l`, the number of closed walks of
length `l` and the number of vertices related to themselves differ by a multiple of `l`. Neither
the vertices nor the relation need be finite or decided, as long as both numbers exist. -/
theorem count_congruent {T : A → A → Prop} {l : Nat} (prime : IsPrime l) {n t : Nat}
    (walks : HasCount Eq (IsClosedWalk T l) n) (loops : HasCount Eq (fun x => T x x) t) :
    Exists fun c => Eq n (Nat.add t (Nat.mul l c)) :=
  have respects {B : Type u} (P : B → Prop) : Respects Eq P := fun _ _ e p =>
    Eq.subst (motive := P) e p
  HasCount.fixed_points eqEquivalence (respects _) (s := rotate) (fun _ _ => congrArg rotate)
    (fun xs h => ⟨(length_rotate xs).trans h.left, closed_rotate xs h.right⟩) prime
    (fun _ h => orbit_rotate h.left) walks
    (match (generalizing := false) l, prime.left with
    | .zero, p => False.elim (Nat.not_lt_zero _ p)
    | .succ m, _ => HasCount.image eqEquivalence loops (List.replicate m.succ)
      (fun x h => ⟨⟨length_constant x m.succ, (path_constant m).mpr h⟩, rotate_constant x m⟩)
      (fun _ _ _ _ e => congrArg _ e) (fun _ _ _ _ e => (cons_inj e).left)
      (fun xs h => match xs, h with
        | .nil, ⟨⟨len, _⟩, _⟩ => False.elim (Nat.succ_ne_zero m len.symm)
        | .cons x xs, ⟨⟨len, closed⟩, turn⟩ =>
          have same : Eq xs (List.replicate m x) := (constant_of_rotate xs turn).trans
            (congrArg (fun k => List.replicate k x) (Nat.succ.inj len))
          ⟨x, (path_constant m).mp (Eq.subst (motive := fun t => Path T x t x) same closed),
            congrArg (List.cons x) same⟩))

/-! ### Walks through a divisible number of middle vertices -/

private theorem list_eq_or_ne (decided : ∀ a b : A, Or (Eq a b) (Not (Eq a b))) :
    (xs ys : List A) → Or (Eq xs ys) (Not (Eq xs ys))
  | .nil, .nil => .inl rfl
  | .nil, .cons _ _ => .inr (fun e => Nat.succ_ne_zero _ (congrArg List.length e).symm)
  | .cons _ _, .nil => .inr (fun e => Nat.succ_ne_zero _ (congrArg List.length e))
  | .cons x xs, .cons y ys => match decided x y, list_eq_or_ne decided xs ys with
    | .inl e, .inl r => .inl (Eq.trans (congrArg (fun t => List.cons t xs) e)
        (congrArg (List.cons y) r))
    | .inr n, _ => .inr (fun e => n (cons_inj e).left)
    | _, .inr n => .inr (fun e => n (cons_inj e).right)

/-- Remove the second entry of a list. -/
private def dropSecond {A : Type u} (xs : List A) : List A :=
  List.rec (motive := fun _ => List A) .nil (fun x xs _ => .cons x
    (List.rec (motive := fun _ => List A) .nil (fun _ zs _ => zs) xs)) xs

/-- The vertex after the second one of a closed walk `x`, `z`, `zs`. -/
private def third {A : Type u} (x : A) (zs : List A) : A :=
  List.rec (motive := fun _ => A) x (fun w _ _ => w) zs

private theorem path_change {T : A → A → Prop} {x z z' : A} : (zs : List A) →
    Path T z zs x → T z' (third x zs) → Path T z' zs x
  | .nil, _, t => t
  | .cons _ _, h, t => ⟨t, h.right⟩

private theorem path_first {T : A → A → Prop} {x z : A} : (zs : List A) →
    Path T z zs x → T z (third x zs)
  | .nil, h => h
  | .cons _ _, h => h.left

/-- **Closed walks through a divisible number of middle vertices.** If the number of vertices `z`
with `T x z` and `T z y` is divisible by `k` for all `x` and `y`, the number of closed walks of
any length from two on is divisible by `k`. -/
theorem dvd_count {T : A → A → Prop} {k l n : Nat}
    (decided : ∀ a b : A, Or (Eq a b) (Not (Eq a b)))
    (middle : ∀ x y, Exists fun c => HasCount Eq (fun z => And (T x z) (T z y)) (Nat.mul k c))
    (two : Nat.le Nat.zero.succ.succ l) (walks : HasCount Eq (IsClosedWalk T l) n) :
    Arithmetic.Dvd k n :=
  HasCount.dvd_of_classes (K := fun xs ys => Eq (dropSecond xs) (dropSecond ys)) eqEquivalence
    (fun _ _ e p => Eq.subst (motive := IsClosedWalk T l) e p) (fun _ _ => congrArg dropSecond)
    (fun _ _ _ _ => Eq.symm) (fun _ _ _ _ _ _ => Eq.trans)
    (fun _ _ _ _ => list_eq_or_ne decided _ _) walks
    (fun xs h => match xs, h with
      | .nil, ⟨len, _⟩ => False.elim (Nat.not_lt_zero _
          (Eq.subst (motive := Nat.le _) len.symm two))
      | .cons _ .nil, ⟨len, _⟩ => False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ
          (Eq.subst (motive := Nat.le _) len.symm two)))
      | .cons x (.cons _ zs), ⟨len, _, path⟩ =>
        let ⟨c, hc⟩ := middle x (third x zs)
        ⟨c, HasCount.image eqEquivalence hc (fun z' => .cons x (.cons z' zs))
          (fun _ t => ⟨⟨len, t.left, path_change zs path t.right⟩, rfl⟩)
          (fun _ _ _ _ e => congrArg (fun t => List.cons x (List.cons t zs)) e)
          (fun _ _ _ _ e => (cons_inj (cons_inj e).right).left)
          (fun ys h => match ys, h with
            | .nil, ⟨_, same⟩ => False.elim (Nat.succ_ne_zero _ (congrArg List.length same))
            | .cons _ .nil, ⟨⟨len', _⟩, _⟩ => False.elim (Nat.succ_ne_zero _
                (Nat.succ.inj (len.trans len'.symm)))
            | .cons y (.cons z' ws), ⟨⟨_, step', path'⟩, same⟩ =>
              have e := cons_inj same
              have goal : Eq (List.cons y (List.cons z' ws)) (List.cons x (List.cons z' zs)) :=
                Eq.trans (congrArg (fun t => List.cons t (List.cons z' ws)) e.left.symm)
                  (congrArg (fun t => List.cons x (List.cons z' t)) e.right.symm)
              ⟨z', ⟨Eq.subst (motive := fun t => T t z') e.left.symm step',
                path_first zs (Eq.subst (motive := fun t => Path T z' t x) e.right.symm
                  (Eq.subst (motive := Path T z' ws) e.left.symm path'))⟩, goal⟩)⟩)

/-! ### Closed walks of a finite relation -/

/-- There are finitely many lists of a given length over a finite type: `m ^ l` of them. -/
theorem hasCount_lists {m : Nat} (h : HasCard (Eq (α := A)) m) : (l : Nat) →
    HasCount (Eq (α := List A)) (fun xs => Eq xs.length l) (Nat.pow m l)
  | .zero => hasCount_one .nil rfl (fun _ e => List.eq_nil_of_length_eq_zero e)
  | .succ l => Eq.subst (motive := HasCount _ _) (Nat.mul_comm m (Nat.pow m l))
      (HasCount.image eqEquivalence
        (HasCount.prod eqEquivalence eqEquivalence h (hasCount_lists h l) (fun _ _ _ p => p))
        (fun p => List.cons p.fst p.snd) (fun _ h => congrArg Nat.succ h.right)
        (fun p q _ _ e => Eq.trans (congrArg (fun t => List.cons t p.snd) e.left)
          (congrArg (List.cons q.fst) e.right))
        (fun _ _ _ _ e => cons_inj e)
        (fun xs h => match xs, h with
          | .nil, e => False.elim (Nat.succ_ne_zero l e.symm)
          | .cons x xs, e => ⟨⟨x, xs⟩, ⟨True.intro, Nat.succ.inj e⟩, rfl⟩))

/-- The closed walks of a decided relation on a finite type can be counted. -/
theorem exists_count {T : A → A → Prop} {m : Nat} (h : HasCard (Eq (α := A)) m)
    (decided : ∀ x y, Or (T x y) (Not (T x y))) (l : Nat) :
    Exists (HasCount (Eq (α := List A)) (IsClosedWalk T l)) :=
  let both {p q : Prop} (hp : Or p (Not p)) (hq : Or q (Not q)) :
      Or (And p q) (Not (And p q)) := match hp, hq with
    | .inl p, .inl q => .inl ⟨p, q⟩
    | .inr n, _ => .inr (fun h => n h.left)
    | _, .inr n => .inr (fun h => n h.right)
  have path (y : A) (xs : List A) : (x : A) → Or (Path T x xs y) (Not (Path T x xs y)) :=
    List.rec (motive := fun xs => (x : A) → Or (Path T x xs y) (Not (Path T x xs y)))
      (fun x => decided x y) (fun z _ ih x => both (decided x z) (ih z)) xs
  let ⟨j, _, hj, _, _⟩ := HasCount.split eqEquivalence (hasCount_lists h l) (Q := Closed T)
    (fun _ _ e p => Eq.subst (motive := Closed T) e p)
    (fun xs _ => List.rec (motive := fun xs => Or (Closed T xs) (Not (Closed T xs)))
      (.inl True.intro) (fun x xs _ => path x xs x) xs)
  ⟨j, hj⟩

end Omega.ClosedWalks

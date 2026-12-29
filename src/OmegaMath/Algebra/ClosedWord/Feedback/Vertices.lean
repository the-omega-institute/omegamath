/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Algebra.ClosedWord.Feedback.Blocks

/-!
Omega original.

Rigidity of the vertex count. Comparable response neighbourhoods agree
because a permutation of vertices exchanges any two edges. No action on
the graph carrier or equivariance of the operation is required.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.Feedback

/-- Unordered edge on the vertices below v, stored in increasing order. -/
structure Edge (v : Nat) where
  lo : Nat
  hi : Nat
  lt : Nat.lt lo hi
  bound : Nat.lt hi v

variable {v : Nat}

/-- The ordered endpoints determine an edge. -/
theorem Edge.ext {e g : Edge v} (p : Eq e.lo g.lo) (q : Eq e.hi g.hi) : Eq e g :=
  Eq.subst (motive := fun x => ∀ (t : Nat.lt x g.hi) (b : Nat.lt g.hi v),
      Eq e (Edge.mk x g.hi t b)) p
    (Eq.subst (motive := fun y => ∀ (t : Nat.lt e.lo y) (b : Nat.lt y v),
      Eq e (Edge.mk e.lo y t b)) q (fun _ _ => rfl)) g.lt g.bound

/-- Equality indicator on vertices. -/
def delta (a b : Nat) : Nat := Bool.rec 0 1 (Nat.beq a b)

/-- Number of coincidences of two endpoint pairs. -/
def tally (a b c d : Nat) :=
  ((delta a c).add (delta a d)).add ((delta b c).add (delta b d))

/-- Intersection size. -/
def incidence (e g : Edge v) := tally e.lo e.hi g.lo g.hi

private theorem split (a b : Nat) : Or (Eq a b) (Not (Eq a b)) :=
  (Bool.eq_false_or_eq_true (Nat.beq a b)).elim
    (fun h => .inl (Nat.eq_of_beq_eq_true h))
    (fun h => .inr (fun e => Bool.false_ne_true
      (h.symm.trans ((congrArg (Nat.beq a) e.symm).trans (Nat.beq_refl _)))))

private theorem hit {a b : Nat} (e : Eq a b) : Eq (delta a b) 1 :=
  congrArg (Bool.rec (motive := fun _ => Nat) 0 1)
    ((congrArg (Nat.beq a) e.symm).trans (Nat.beq_refl _))

private theorem miss {a b : Nat} (n : Not (Eq a b)) : Eq (delta a b) 0 :=
  (Bool.eq_false_or_eq_true (Nat.beq a b)).elim
    (fun e => False.elim (n (Nat.eq_of_beq_eq_true e)))
    (congrArg (Bool.rec (motive := fun _ => Nat) 0 1))

private theorem symm (e g : Edge v) : Eq (incidence e g) (incidence g e) :=
  have s (a b : Nat) : Eq (delta a b) (delta b a) :=
    (split a b).elim (fun h => (hit h).trans (hit h.symm).symm)
      (fun h => (miss h).trans (miss (fun e => h e.symm)).symm)
  (Eq.map₂ Nat.add (Eq.map₂ Nat.add (s _ _) (s _ _))
    (Eq.map₂ Nat.add (s _ _) (s _ _))).trans (Nat.add_add_add_comm _ _ _ _)

private def swap (a b x : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) x a (Nat.beq x b)) b (Nat.beq x a)

private theorem swapL (a b : Nat) : Eq (swap a b a) b :=
  congrArg (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) a a (Nat.beq a b)) b) (Nat.beq_refl a)

private theorem off {a b : Nat} (h : Not (Eq a b)) : Eq (Nat.beq a b) .false :=
  (Bool.eq_false_or_eq_true (Nat.beq a b)).elim
    (fun e => False.elim (h (Nat.eq_of_beq_eq_true e))) (fun e => e)

private theorem swapR (a b : Nat) : Eq (swap a b b) a :=
  (split b a).elim (fun e => (congrArg (swap a b) e).trans ((swapL _ _).trans e))
    (fun h => (congrArg (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) b a (Nat.beq b b)) b)
      (off h)).trans (congrArg (Bool.rec (motive := fun _ => Nat) b a) (Nat.beq_refl b)))

private theorem swapAway {a b x : Nat} (h : Not (Eq x a)) (k : Not (Eq x b)) :
    Eq (swap a b x) x :=
  (congrArg (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) x a (Nat.beq x b)) b)
    (off h)).trans (congrArg (Bool.rec (motive := fun _ => Nat) x a) (off k))

private theorem swapCases (a b x : Nat) {P : Nat → Prop}
    (l : P a) (r : P b) (other : Not (Eq x a) → Not (Eq x b) → P x) : P x :=
  (split x a).elim (fun e => Eq.subst (motive := P) e.symm l)
    (fun h => (split x b).elim (fun e => Eq.subst (motive := P) e.symm r) (other h))

private theorem swapBound {a b x : Nat} (h : Nat.lt a v) (k : Nat.lt b v) (t : Nat.lt x v) :
    Nat.lt (swap a b x) v :=
  swapCases a b x (P := fun y => Nat.lt (swap a b y) v)
    (Eq.subst (motive := fun y => Nat.lt y v) (swapL _ _).symm k)
    (Eq.subst (motive := fun y => Nat.lt y v) (swapR _ _).symm h)
    (fun p q => Eq.subst (motive := fun y => Nat.lt y v) (swapAway p q).symm t)

private theorem injective (a b x y : Nat) (e : Eq (swap a b x) (swap a b y)) : Eq x y :=
  have inv (z : Nat) : Eq (swap a b (swap a b z)) z :=
    swapCases a b z (P := fun w => Eq (swap a b (swap a b w)) w)
      ((congrArg (swap a b) (swapL _ _)).trans (swapR _ _))
      ((congrArg (swap a b) (swapR _ _)).trans (swapL _ _))
      (fun p q => (congrArg (swap a b) (swapAway p q)).trans (swapAway p q))
  (inv x).symm.trans ((congrArg (swap a b) e).trans (inv y))

private theorem swapTally (a b x y w z : Nat) :
    Eq (tally (swap a b x) (swap a b y) (swap a b w) (swap a b z)) (tally x y w z) :=
  have keep (u t : Nat) : Eq (delta (swap a b u) (swap a b t)) (delta u t) :=
    (split u t).elim (fun e => (hit (congrArg (swap a b) e)).trans (hit e).symm)
      (fun h => (miss (fun e => h (injective a b u t e))).trans (miss h).symm)
  Eq.map₂ Nat.add (Eq.map₂ Nat.add (keep _ _) (keep _ _))
    (Eq.map₂ Nat.add (keep _ _) (keep _ _))

private theorem ordered {x y : Nat} (hx : Nat.lt x v) (hy : Nat.lt y v) (ne : Not (Eq x y)) :
    Exists fun e : Edge v => ∀ a b, Eq (tally a b e.lo e.hi) (tally a b x y) :=
  match Nat.lt_trichotomy x y with
  | .inl h => ⟨⟨x, y, h, hy⟩, fun _ _ => rfl⟩
  | .inr (.inl e) => False.elim (ne e)
  | .inr (.inr h) => ⟨⟨y, x, h, hx⟩, fun _ _ =>
      Eq.map₂ Nat.add (Nat.add_comm _ _) (Nat.add_comm _ _)⟩

private theorem aligned (e g : Edge v) (c d : Nat) (hc : Nat.lt c v) (hd : Nat.lt d v)
    (cd : Not (Eq c d)) (ad : Not (Eq e.lo d)) (bc : Not (Eq e.hi c)) :
    Exists fun u : Edge v => And (Eq (incidence e u) (tally c d g.lo g.hi))
      (Eq (tally c d u.lo u.hi) (incidence e g)) :=
  let p := fun x => swap e.lo c (swap e.hi d x)
  have bounded (x) (h : Nat.lt x v) : Nat.lt (p x) v :=
    swapBound (Nat.lt_trans e.lt e.bound) hc (swapBound e.bound hd h)
  have ne : Not (Eq (p g.lo) (p g.hi)) := fun h => Nat.ne_of_lt g.lt
    (injective _ _ _ _ (injective _ _ _ _ h))
  let ⟨u, hu⟩ := ordered (bounded _ (Nat.lt_trans g.lt g.bound)) (bounded _ g.bound) ne
  have keep {x y a b : Nat} (s : Eq (p x) a) (t : Eq (p y) b) :
      Eq (tally a b u.lo u.hi) (tally x y g.lo g.hi) :=
    (hu _ _).trans ((Eq.map₂ (fun i j => tally i j (p g.lo) (p g.hi)) s.symm t.symm).trans
      ((swapTally _ _ _ _ _ _).trans (swapTally _ _ _ _ _ _)))
  have aa : Eq (p e.lo) c := (congrArg (swap e.lo c)
    (swapAway (Nat.ne_of_lt e.lt) ad)).trans (swapL _ _)
  have bb : Eq (p e.hi) d := (congrArg (swap e.lo c) (swapL _ _)).trans
    (swapAway (fun t => ad t.symm) (fun t => cd t.symm))
  have cc : Eq (p c) e.lo := (congrArg (swap e.lo c)
    (swapAway (fun t => bc t.symm) cd)).trans (swapR _ _)
  have dd : Eq (p d) e.hi := (congrArg (swap e.lo c) (swapR _ _)).trans
    (swapAway (Nat.ne_of_gt e.lt) bc)
  ⟨u, keep cc dd, keep aa bb⟩

/-- Exchange two edges while carrying an arbitrary test edge along. -/
theorem exchange (e f g : Edge v) :
    Exists fun u : Edge v => And (Eq (incidence e u) (incidence f g))
      (Eq (incidence f u) (incidence e g)) :=
  have hc := Nat.lt_trans f.lt f.bound
  have flip (p : Not (Eq e.lo f.lo)) (q : Not (Eq e.hi f.hi)) :
      Exists fun u : Edge v => And (Eq (incidence e u) (incidence f g))
        (Eq (incidence f u) (incidence e g)) :=
    let ⟨u, a, b⟩ := aligned e g _ _ f.bound hc (Nat.ne_of_gt f.lt) p q
    ⟨u, a.trans (Nat.add_comm _ _), (Nat.add_comm _ _).trans b⟩
  (split e.lo f.hi).elim
    (fun h => flip (fun t => Nat.ne_of_lt f.lt (t.symm.trans h))
      (fun t => Nat.ne_of_lt e.lt (h.trans t.symm)))
    (fun h => (split e.hi f.lo).elim
      (fun k => flip (fun t => Nat.ne_of_lt e.lt (t.trans k.symm))
        (fun t => Nat.ne_of_lt f.lt (k.symm.trans t)))
      (fun k => aligned e g _ _ hc f.bound (Nat.ne_of_lt f.lt) h k))

private theorem four {a b c d : Nat} (h : Nat.lt a b) (k : Nat.lt b c)
    (l : Nat.lt c d) (p : Nat.lt d v) : Nat.le 4 v :=
  Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Nat.succ_le_succ
    (Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Nat.succ_le_succ
      (Nat.zero_le a)) h)) k)) l)) p

private theorem orderedTypes (e g : Edge v) (ne : Not (Eq e g)) (p : Nat.le e.lo g.lo) :
    Or (Eq (incidence e g) 1) (And (Eq (incidence e g) 0) (Nat.le 4 v)) :=
  have ad := miss (Nat.ne_of_lt (Nat.lt_of_le_of_lt p g.lt))
  have sum {x y z : Nat} (a : Eq (delta e.lo g.lo) x)
      (b : Eq (delta e.hi g.lo) y) (c : Eq (delta e.hi g.hi) z) :
      Eq (incidence e g) ((x.add 0).add (y.add z)) :=
    Eq.map₂ Nat.add (Eq.map₂ Nat.add a ad) (Eq.map₂ Nat.add b c)
  match Nat.lt_or_eq_of_le p with
  | .inr ac =>
    have bd : Not (Eq e.hi g.hi) := fun t => ne
      (Edge.ext ac t)
    .inl (sum (hit ac) (miss (fun t => Nat.ne_of_lt e.lt (ac.trans t.symm))) (miss bd))
  | .inl ac =>
    let a := miss (Nat.ne_of_lt ac)
    match Nat.lt_trichotomy e.hi g.lo with
    | .inl bc => .inr ⟨sum a (miss (Nat.ne_of_lt bc))
        (miss (Nat.ne_of_lt (Nat.lt_trans bc g.lt))), four e.lt bc g.lt g.bound⟩
    | .inr (.inl bc) => .inl (sum a (hit bc)
        (miss (fun t => Nat.ne_of_lt g.lt (bc.symm.trans t))))
    | .inr (.inr bc) =>
      let b := miss (Nat.ne_of_gt bc)
      match Nat.lt_trichotomy e.hi g.hi with
      | .inl bd => .inr ⟨sum a b (miss (Nat.ne_of_lt bd)), four ac bc bd g.bound⟩
      | .inr (.inl bd) => .inl (sum a b (hit bd))
      | .inr (.inr bd) => .inr ⟨sum a b (miss (Nat.ne_of_gt bd)), four ac g.lt bd e.bound⟩

/-- Distinct edges meet once or require four vertices. -/
theorem incidenceTypes (e g : Edge v) (ne : Not (Eq e g)) :
    Or (Eq (incidence e g) 1) (And (Eq (incidence e g) 0) (Nat.le 4 v)) :=
  (Nat.le_total e.lo g.lo).elim (orderedTypes e g ne)
    (fun p => (orderedTypes g e (fun t => ne t.symm) p).elim
      (fun h => .inl ((symm e g).trans h))
      (fun h => .inr ⟨(symm e g).trans h.left, h.right⟩))

/-- A response on distinct edges takes both truth values. -/
def Mixed (v : Nat) (r : Nat → Bool) :=
  And (Exists fun e : Edge v => Exists fun g => And (Not (Eq e g)) (Eq (r (incidence e g)) .true))
    (Exists fun e : Edge v => Exists fun g => And (Not (Eq e g)) (Eq (r (incidence e g)) .false))

/-- Associativity with absorbing zero, two-sided detection and an incidence
response. The witness field expresses that a nonempty graph contains an edge. -/
structure Axioms (v : Nat) (X : Type) (f : X → X → X) (z : X)
    (a : Edge v → X) (m : X → Edge v → Bool) (r : Nat → Bool) : Prop where
  assoc : ∀ x y w, Eq (f (f x y) w) (f x (f y w))
  left : ∀ x, Eq (f z x) z
  right : ∀ x, Eq (f x z) z
  witness : ∀ x, Not (Eq x z) → Exists fun e => Not (Eq (m x e) (m z e))
  detect : ∀ u x y, Eq (f u x) (f u y) → ∀ e, Not (Eq (f u (a e)) z) → Eq (m x e) (m y e)
  detect' : ∀ u x y, Eq (f x u) (f y u) → ∀ e, Not (Eq (f (a e) u) z) → Eq (m x e) (m y e)
  live : ∀ e g, Eq (r (incidence e g)) .true → Not (Eq (f (a e) (a g)) z)
  silent : ∀ e g, Eq (r (incidence e g)) .false → Eq (f (a e) (a g)) z
  both : Mixed v r

variable {X : Type} {f : X → X → X} {z : X} {a : Edge v → X}
  {m : X → Edge v → Bool} {r : Nat → Bool}

/-- The live response relation. -/
def Live (r : Nat → Bool) (e g : Edge v) := Eq (r (incidence e g)) .true

private theorem symmetric {e g : Edge v} (h : Live r e g) : Live r g e :=
  (congrArg r (symm g e)).trans h

private theorem regular {u w : Edge v} (h : ∀ g, Live r u g → Live r w g) (g : Edge v) :
    Iff (Live r u g) (Live r w g) :=
  let ⟨t, p, q⟩ := exchange u w g
  ⟨h g, fun e => (congrArg r q.symm).trans (h t ((congrArg r p).trans e))⟩

/-- A live product contains an edge whose neighbourhood lies in both
input neighbourhoods. Exchange turns both inclusions into equalities. -/
theorem Axioms.twins (h : Axioms v X f z a m r) {u w : Edge v} (p : Live r u w) (g : Edge v) :
    Iff (Live r u g) (Live r w g) :=
  let ⟨e, he⟩ := h.witness _ (h.live u w p)
  have l (t : Edge v) (s : Live r e t) : Live r u t :=
    (Bool.eq_false_or_eq_true (r (incidence t u))).elim (fun q => symmetric q)
      (fun q =>
        have b := (h.assoc (a t) (a u) (a w)).symm.trans
          ((congrArg (fun x => f x (a w)) (h.silent t u q)).trans (h.left _))
        False.elim (he (h.detect _ _ _ (b.trans (h.right _).symm) e (h.live t e (symmetric s)))))
  have k (t : Edge v) (s : Live r e t) : Live r w t :=
    (Bool.eq_false_or_eq_true (r (incidence w t))).elim (fun q => q)
      (fun q =>
        have b := (h.assoc (a u) (a w) (a t)).trans
          ((congrArg (f (a u)) (h.silent w t q)).trans (h.right _))
        False.elim (he (h.detect' _ _ _ (b.trans (h.left _).symm) e (h.live e t s))))
  (regular l g).symm.trans (regular k g)

/-- Every edge responds to itself. -/
theorem Axioms.reflexive (h : Axioms v X f z a m r) (e : Edge v) : Live r e e :=
  let ⟨u, w, _, p⟩ := h.both.left
  let ⟨t, _, s⟩ := exchange u e w
  have q : Live r e t := (congrArg r s).trans p
  (h.twins q e).mpr (symmetric q)

private theorem incidenceChoice (h : Mixed v r) : And (Nat.le 4 v) (Not (Eq (r 0) (r 1))) :=
  let ⟨⟨u, w, p, hp⟩, ⟨x, y, q, hq⟩⟩ := h
  have diff {i j : Nat} (s : Eq (incidence u w) i) (t : Eq (incidence x y) j) :
      Not (Eq (r i) (r j)) :=
    fun k => Bool.false_ne_true (hq.symm.trans ((congrArg r t).trans
      (k.symm.trans ((congrArg r s.symm).trans hp))))
  (incidenceTypes u w p).elim
    (fun s => (incidenceTypes x y q).elim (fun t => False.elim (diff s t rfl))
      (fun t => ⟨t.right, fun k => diff s t.left k.symm⟩))
    (fun s => (incidenceTypes x y q).elim (fun t => ⟨s.right, diff s.left t⟩)
      (fun t => False.elim (diff s.left t.left rfl)))

/-- The chains 01–12–23 and 01–23–04 force four vertices and disjoint response. -/
theorem Axioms.rigidity (h : Axioms v X f z a m r) :
    And (Eq v 4) (And (Eq (r 0) .true) (Eq (r 1) .false)) :=
  let ⟨lo, ne⟩ := incidenceChoice h.both
  have b3 : Nat.lt 3 v := lo
  have b2 := Nat.lt_trans (Nat.le_refl 3) b3
  let x : Edge v := ⟨0, 1, Nat.le_refl 1, Nat.lt_trans (Nat.le_refl 2) b2⟩
  let y : Edge v := ⟨1, 2, Nat.le_refl 2, b2⟩
  let w : Edge v := ⟨2, 3, Nat.le_refl 3, b3⟩
  have no : Eq (r 1) .false := (Bool.eq_false_or_eq_true (r 1)).elim
    (fun q => False.elim (ne (((h.twins (u := x) (w := y) q w).mpr q).trans q.symm)))
    (fun q => q)
  have yes : Eq (r 0) .true := (Bool.eq_false_or_eq_true (r 0)).elim
    (fun q => q) (fun q => False.elim (ne (q.trans no.symm)))
  have exactFour : Eq v 4 := (Nat.eq_or_lt_of_le lo).elim (fun e => e.symm)
    (fun p =>
      let t : Edge v := ⟨0, 4, Nat.le_of_ble_eq_true rfl, p⟩
      False.elim (Bool.false_ne_true (no.symm.trans ((h.twins (u := x) (w := w) yes t).mpr yes))))
  ⟨exactFour, yes, no⟩

end Omega.ClosedWord.Feedback

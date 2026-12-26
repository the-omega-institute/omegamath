/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.Multigraph
public import OmegaMath.Combinatorics.BooleanColoringParity
public import OmegaMath.Data.Enumeration.Constructions

/-!
Omega original.

Multigraphs with a sign on every edge. The double cover has two signed copies of every vertex.
A linked class can be oriented exactly when no chain returns to a vertex with the opposite sign,
and the representatives computed on the double cover decide this.
-/

noncomputable section

@[expose] public section

namespace Omega.Multigraph

/-- The product of two signs, with true as the sign minus. -/
abbrev times (s t : Bool) : Bool := BooleanColoringParity.xor s t

private theorem times_assoc (s t u : Bool) : Eq (times (times s t) u) (times s (times t u)) :=
  Bool.rec (Bool.rec (Bool.rec rfl rfl u) (Bool.rec rfl rfl u) t)
    (Bool.rec (Bool.rec rfl rfl u) (Bool.rec rfl rfl u) t) s

/-- The order of two signs does not matter. -/
theorem times_comm (s t : Bool) : Eq (times s t) (times t s) :=
  Bool.rec (Bool.rec rfl rfl t) (Bool.rec rfl rfl t) s

private theorem times_self (s : Bool) : Eq (times s s) .false := Bool.rec rfl rfl s

private theorem times_left_comm (s t u : Bool) :
    Eq (times s (times t u)) (times t (times s u)) :=
  (times_assoc s t u).symm.trans ((congrArg (fun a => times a u) (times_comm s t)).trans
    (times_assoc t s u))

private theorem times_cancel (s t : Bool) : Eq (times s (times s t)) t :=
  Bool.rec (Bool.rec rfl rfl t) (Bool.rec rfl rfl t) s

private theorem eq_or_opposite (s t : Bool) : Or (Eq s t) (Eq s (times .true t)) :=
  Bool.rec (Bool.rec (Or.inl rfl) (Or.inr rfl) t) (Bool.rec (Or.inr rfl) (Or.inl rfl) t) s

variable {E : Type u} {V : Type v} (M : Multigraph E V) (sign : E → Bool)

/-- The double cover: every vertex and every edge has two signed copies, and an edge multiplies
the sign by its own. -/
def cover : Multigraph (Prod E Bool) (Prod V Bool) where
  edges := M.edges.prod .bool
  test := M.test.prod .bool
  source := fun e => ⟨M.source e.fst, e.snd⟩
  target := fun e => ⟨M.target e.fst, times (sign e.fst) e.snd⟩

/-- The signs `ε` orient the class of `q`: across every edge of the class they differ by the sign
of the edge. -/
def Orients (q : V) (ε : V → Bool) : Prop :=
  ∀ e, M.Linked q (M.source e) → Eq (ε (M.source e)) (times (sign e) (ε (M.target e)))

/-- The class of `q` has an orientation. -/
def Orientable (q : V) : Prop := Exists (M.Orients sign q)

/-- The sign with which a chain from `f` arrives at `g`. -/
def relativeSign (f g : V) : Bool := ((M.cover sign).linkedTest ⟨f, .false⟩ ⟨g, .false⟩).not

/-- The computed test whether the class of `q` has an orientation. -/
def orientableTest (q : V) : Bool := ((M.cover sign).linkedTest ⟨q, .false⟩ ⟨q, .true⟩).not

/-- Linked signed vertices lie over linked vertices. -/
theorem linked_of_cover {p q : Prod V Bool} (h : (M.cover sign).Linked p q) :
    M.Linked p.fst q.fst :=
  Linked.rec (motive := fun p q _ => M.Linked p.fst q.fst) (fun e => .edge e.fst)
    (fun _ => .refl _) (fun _ => Linked.symm) (fun _ _ => Linked.trans) h

/-- Links of signed vertices are kept when all signs are multiplied by the same sign. -/
theorem cover_times (u : Bool) {p q : Prod V Bool} (h : (M.cover sign).Linked p q) :
    (M.cover sign).Linked ⟨p.fst, times u p.snd⟩ ⟨q.fst, times u q.snd⟩ :=
  Linked.rec (motive := fun p q _ => (M.cover sign).Linked ⟨p.fst, times u p.snd⟩
      ⟨q.fst, times u q.snd⟩)
    (fun (e : Prod E Bool) => Eq.subst (motive := fun s => (M.cover sign).Linked
        ⟨M.source e.fst, times u e.snd⟩ ⟨M.target e.fst, s⟩)
      (times_left_comm (sign e.fst) u e.snd)
      (Linked.edge (M := M.cover sign) ⟨e.fst, times u e.snd⟩))
    (fun _ => .refl _) (fun _ => Linked.symm) (fun _ _ => Linked.trans) h

/-- A chain between two vertices arrives with some sign. -/
theorem exists_cover {f g : V} (h : M.Linked f g) :
    Exists (fun s => (M.cover sign).Linked ⟨f, .false⟩ ⟨g, s⟩) :=
  Linked.rec (motive := fun f g _ => Exists (fun s => (M.cover sign).Linked ⟨f, .false⟩ ⟨g, s⟩))
    (fun e => Exists.intro (times (sign e) .false) (Linked.edge (M := M.cover sign) ⟨e, .false⟩))
    (fun _ => Exists.intro .false (.refl _))
    (fun {f g} _ h => h.elim (fun s k => Exists.intro s
      (Eq.subst (motive := fun t => (M.cover sign).Linked ⟨g, t⟩ ⟨f, s⟩) (times_self s)
        (M.cover_times sign s k).symm)))
    (fun _ _ h g => h.elim (fun s k => g.elim (fun t l =>
      Exists.intro (times s t) (k.trans (M.cover_times sign s l))))) h

private theorem not_true {b : Bool} (h : Eq b.not .true) : Eq b .false :=
  Bool.rec (motive := fun b => Eq b.not .true → Eq b .false) (fun _ => rfl) (fun h => h.symm) b h

/-- The relative sign is the sign with which some chain arrives. -/
theorem linked_relativeSign {f g : V} (h : M.Linked f g) :
    (M.cover sign).Linked ⟨f, .false⟩ ⟨g, M.relativeSign sign f g⟩ :=
  (bool_cases ((M.cover sign).linkedTest ⟨f, .false⟩ ⟨g, .false⟩)).elim
    (fun out => Eq.subst (motive := fun b : Bool => (M.cover sign).Linked ⟨f, .false⟩ ⟨g, b.not⟩)
      out.symm ((M.exists_cover sign h).elim (fun s k => (bool_cases s).elim
        (fun plus => (Bool.ne_false_of_eq_true (((M.cover sign).linkedTest_iff _ _).mpr
          (Eq.subst (motive := fun s => (M.cover sign).Linked ⟨f, .false⟩ ⟨g, s⟩) plus k))
            out).elim)
        (fun minus => Eq.subst (motive := fun s => (M.cover sign).Linked ⟨f, .false⟩ ⟨g, s⟩)
          minus k))))
    (fun t => Eq.subst (motive := fun b : Bool => (M.cover sign).Linked ⟨f, .false⟩ ⟨g, b.not⟩)
      t.symm (((M.cover sign).linkedTest_iff _ _).mp t))

/-- Along links of signed vertices, an orientation multiplied by the sign is constant. -/
theorem Orients.cover {q : V} {ε : V → Bool} (h : M.Orients sign q ε) {a b : Prod V Bool}
    (link : (M.cover sign).Linked a b) (base : M.Linked q a.fst) :
    Eq (times (ε a.fst) a.snd) (times (ε b.fst) b.snd) :=
  let P (a b : Prod V Bool) : Prop :=
    M.Linked q a.fst → Eq (times (ε a.fst) a.snd) (times (ε b.fst) b.snd)
  Linked.rec (motive := fun a b _ => P a b)
    (fun e base => (congrArg (fun s => times s e.snd) (h e.fst base)).trans
      ((times_assoc _ _ _).trans (times_left_comm _ _ _)))
    (fun _ _ => rfl)
    (fun {a b : Prod V Bool} (k : (M.cover sign).Linked a b) ih base =>
      (ih (base.trans (M.linked_of_cover sign k).symm)).symm)
    (fun {a b c : Prod V Bool} (k : (M.cover sign).Linked a b) _ (ih : P a b)
        (ih' : P b c) base =>
      (ih base).trans (ih' (base.trans (M.linked_of_cover sign k))))
    link base

/-- The class of `q` has an orientation exactly when no chain returns to `q` with the opposite
sign, and then the relative signs are one. -/
theorem orients_relativeSign {q : V}
    (h : Not ((M.cover sign).Linked ⟨q, .false⟩ ⟨q, .true⟩)) :
    M.Orients sign q (M.relativeSign sign q) :=
  fun e base =>
    let s := M.relativeSign sign q (M.source e)
    let t := M.relativeSign sign q (M.target e)
    have atSource := M.linked_relativeSign sign base
    have atTarget := M.linked_relativeSign sign (base.trans (.edge e))
    have moved : (M.cover sign).Linked ⟨q, .false⟩ ⟨M.target e, times (sign e) s⟩ :=
      atSource.trans (Linked.edge (M := M.cover sign) ⟨e, s⟩)
    (eq_or_opposite t (times (sign e) s)).elim
      (fun same => ((congrArg (times (sign e)) same).trans (times_cancel (sign e) s)).symm)
      (fun opposite => (h (atTarget.trans
        (Eq.subst (motive := fun r => (M.cover sign).Linked ⟨M.target e, r⟩ ⟨q, .true⟩)
          opposite.symm (M.cover_times sign .true moved).symm))).elim)

/-- The class of `q` has an orientation exactly when no chain returns to `q` with the opposite
sign. -/
theorem orientable_iff (q : V) :
    Iff (M.Orientable sign q) (Not ((M.cover sign).Linked ⟨q, .false⟩ ⟨q, .true⟩)) :=
  Iff.intro
    (fun h link => h.elim (fun ε o =>
      have same : Eq (ε q) (times (ε q) .true) := Orients.cover M sign o link (.refl q)
      (bool_cases (ε q)).elim
        (fun f => Bool.ne_false_of_eq_true (congrArg (fun s => times s .true) f)
          (same.symm.trans f))
        (fun t => Bool.ne_false_of_eq_true (same.symm.trans t)
          (congrArg (fun s => times s .true) t))))
    (fun h => Exists.intro _ (M.orients_relativeSign sign h))

/-- The computed test succeeds exactly on the classes with an orientation. -/
theorem orientableTest_iff (q : V) :
    Iff (Eq (M.orientableTest sign q) .true) (M.Orientable sign q) :=
  Iff.trans (Iff.intro
    (fun t link => Bool.ne_false_of_eq_true (((M.cover sign).linkedTest_iff _ _).mpr link)
      (not_true t))
    (fun h => congrArg Bool.not (Bool.eq_false_of_ne_true (fun t =>
      h (((M.cover sign).linkedTest_iff _ _).mp t))))) (M.orientable_iff sign q).symm

/-- A linked class has an orientation or it has none. -/
theorem orientable_or_not (q : V) : Or (M.Orientable sign q) (Not (M.Orientable sign q)) :=
  (bool_cases (M.orientableTest sign q)).elim
    (fun f => Or.inr (fun h => Bool.ne_false_of_eq_true ((M.orientableTest_iff sign q).mpr h) f))
    (fun t => Or.inl ((M.orientableTest_iff sign q).mp t))

/-- The relative signs orient every class that has an orientation. -/
theorem Orientable.orients {q : V} (h : M.Orientable sign q) :
    M.Orients sign q (M.relativeSign sign q) :=
  M.orients_relativeSign sign ((M.orientable_iff sign q).mp h)

/-- Without an orientation some chain returns with the opposite sign. -/
theorem linked_opposite {q : V} (h : Not (M.Orientable sign q)) :
    (M.cover sign).Linked ⟨q, .false⟩ ⟨q, .true⟩ :=
  ((M.cover sign).linked_or_not _ _).elim (fun h => h)
    (fun n => (h ((M.orientable_iff sign q).mpr n)).elim)

/-- An orientation of a class orients it from each of its vertices. -/
theorem Orients.of_linked {q r : V} {ε : V → Bool} (h : M.Orients sign q ε) (link : M.Linked q r) :
    M.Orients sign r ε := fun e base => h e (link.trans base)

/-- An orientation determines the relative signs inside its class. -/
theorem Orients.relativeSign_eq {q f g : V} {ε : V → Bool} (h : M.Orients sign q ε)
    (base : M.Linked q f) (link : M.Linked f g) :
    Eq (M.relativeSign sign f g) (times (ε g) (ε f)) :=
  have same : Eq (ε f) (times (ε g) (M.relativeSign sign f g)) :=
    Orients.cover M sign h (M.linked_relativeSign sign link) base
  ((congrArg (times (ε g)) same).trans (times_cancel (ε g) _)).symm

end Omega.Multigraph

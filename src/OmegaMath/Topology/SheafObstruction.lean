/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Bool
public import OmegaInit.Data.Nat.Basic
public import OmegaInit.NotationExtra
public import OmegaInit.RCases
public import OmegaMath.Combinatorics.NotAllEqual
public import OmegaMath.Computability.ActiveProbingSeparation

noncomputable section

@[expose] public section

set_option warningAsError true

-- Constructor proposition equalities would introduce propositional extensionality.
set_option genInjectivity false

/-!
Finite local-to-global obstructions and an observation-relative reflective advantage.
All assignments, constraints and policy classes below are explicit finite objects.
No equality of functions or propositions is used in the proofs.
-/
namespace Omega.SheafObstruction

open ActiveProbing (errorBit)

local instance (n m : Nat) : Decidable (Nat.le n m) := Nat.decLe n m
local instance (n m : Nat) : Decidable (Nat.lt n m) := Nat.decLt n m

/-- Four charts, also used as the four sites of the frustrated cycle. -/
inductive Chart where
  | c0 | c1 | c2 | c3

/-- A binary assignment on the four sites of a cycle. -/
structure CycleAssignment where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

/-- Three positive edges and one negative edge around a four-cycle. -/
noncomputable def cycleChart : Chart → CycleAssignment → Prop
  | .c0, s => (Omega.Eq (s.a) (s.b))
  | .c1, s => (Omega.Eq (s.b) (s.c))
  | .c2, s => (Omega.Eq (s.c) (s.d))
  | .c3, s => (Omega.Ne (s.d) (s.a))

instance (chart : Chart) (s : CycleAssignment) : Decidable (cycleChart chart s) := by
  cases chart <;> unfold cycleChart <;> exact Omega.inferInstance

/-- An exact assignment satisfying every chart except the indicated omitted one. -/
noncomputable def cyclePuncture : Chart → CycleAssignment
  | .c0 => ⟨Omega.Bool.false, Omega.Bool.true, Omega.Bool.true, Omega.Bool.true⟩
  | .c1 => ⟨Omega.Bool.false, Omega.Bool.false, Omega.Bool.true, Omega.Bool.true⟩
  | .c2 => ⟨Omega.Bool.false, Omega.Bool.false, Omega.Bool.false, Omega.Bool.true⟩
  | .c3 => ⟨Omega.Bool.false, Omega.Bool.false, Omega.Bool.false, Omega.Bool.false⟩

/-- Each of the four three-chart subfamilies has an exact consistent assignment. -/
theorem cycle_every_three (omitted chart : Chart) (h : (Omega.Ne (chart) (omitted))) :
    cycleChart chart (cyclePuncture omitted) := by
  cases omitted <;> cases chart <;> first
    | exact False.elim (h rfl)
    | exact Omega.of_decide_eq_true rfl

/-- Every proper collection of charts has an exact consistent assignment. -/
theorem cycle_every_proper (included : Chart → Prop) (omitted : Chart)
    (missing : (Omega.Not (included omitted))) :
    (Omega.Exists (fun (s : CycleAssignment) => ∀ chart, included chart → cycleChart chart s)) := by
  refine ⟨cyclePuncture omitted, ?_⟩
  intro chart hc
  apply cycle_every_three omitted chart
  intro he
  cases he
  exact missing hc

/-- The four local parity constraints have no global section. -/
theorem cycle_no_global (s : CycleAssignment) : (Omega.Not ((∀ chart, cycleChart chart s))) := by
  intro h
  exact h .c3 ((h .c0).trans ((h .c1).trans (h .c2))).symm

/-- A deterministic global shared label would give a forbidden global section. -/
theorem cycle_no_shared_label_factorization {Label : Type} (label : Label)
    (readA readB readC readD : Label → Bool) :
    (Omega.Not ((∀ chart, cycleChart chart
      ⟨readA label, readB label, readC label, readD label⟩))) :=
  cycle_no_global _

/-- Each positive or negative edge is locally satisfiable. -/
theorem cycle_each_chart_satisfiable (chart : Chart) :
    (Omega.Exists (fun (s : CycleAssignment) => cycleChart chart s)) := by
  cases chart
  next =>
    exact ⟨⟨Omega.Bool.false, Omega.Bool.false, Omega.Bool.false, Omega.Bool.false⟩, rfl⟩
  next =>
    exact ⟨⟨Omega.Bool.false, Omega.Bool.false, Omega.Bool.false, Omega.Bool.false⟩, rfl⟩
  next =>
    exact ⟨⟨Omega.Bool.false, Omega.Bool.false, Omega.Bool.false, Omega.Bool.false⟩, rfl⟩
  next =>
    exact ⟨⟨Omega.Bool.false, Omega.Bool.false, Omega.Bool.false, Omega.Bool.true⟩,
      by exact Omega.of_decide_eq_true rfl⟩

/-- The existing three-party binary assignment type. -/
abbrev Triple := NotAllEqual.Triple

local instance : DecidableEq F2 := F2.decEq

/-- Coordinatewise addition over the two-element field. -/
noncomputable def tripleXor (x y : Triple) : Triple :=
  ⟨x.fst.add y.fst, x.snd.fst.add y.snd.fst, x.snd.snd.add y.snd.snd⟩

/-- The non-affine not-all-equal three-party relation. -/
abbrev nae (s : Triple) : Prop := Eq (NotAllEqual.nae s) .one

instance (s : Triple) : Decidable (nae s) := F2.decEq _ _

/-- NAE is the binary cube with its two constant words removed. -/
theorem nae_exact (s : Triple) :
    (Omega.Iff (nae s) ((Omega.And ((Omega.Ne (s) (⟨.zero, .zero, .zero⟩))) ((Omega.Ne (s) (⟨.one,
        .one, .one⟩)))))) := by
  rcases s with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> exact Omega.of_decide_eq_true rfl

/-- Even parity with its zero word punctured: exactly 011, 101 and 110. -/
noncomputable def puncturedParity (s : Triple) : Prop :=
  (Omega.And ((Omega.Eq ((s.fst.add s.snd.fst).add s.snd.snd) (.zero))) (nae s))

instance (s : Triple) : Decidable (puncturedParity s) :=
  inferInstanceAs (Decidable ((Omega.And ((Omega.Eq ((s.fst.add s.snd.fst).add s.snd.snd) (.zero))
      ) (nae s))))

/-- Explicit characterization of the three allowed punctured-parity words. -/
theorem puncturedParity_exact (s : Triple) :
    (Omega.Iff (puncturedParity s) ((Omega.Or ((Omega.Eq (s) (⟨.zero, .one, .one⟩))) ((Omega.Or
        ((Omega.Eq (s) (⟨.one, .zero, .one⟩))) ((Omega.Eq (s) (⟨.one, .one, .zero⟩)))))))) := by
  rcases s with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> exact Omega.of_decide_eq_true rfl

/-- Affine binary relations are closed under the ternary operation x+y+z. -/
noncomputable def TernaryXorClosed (relation : Triple → Prop) : Prop :=
  ∀ x y z, relation x → relation y → relation z →
    relation (tripleXor (tripleXor x y) z)

/-- NAE is non-affine, witnessed by 001 + 010 + 100 = 111. -/
theorem nae_not_affine : (Omega.Not (TernaryXorClosed nae)) :=
  fun h => NotAllEqual.noMaltsev (fun a b c => (a.add b).add c) h
    (fun a b => F2.rec (F2.rec rfl rfl b) (F2.rec rfl rfl b) a)
    (fun a b => F2.rec (F2.rec rfl rfl b) (F2.rec rfl rfl b) a)

/-- Punctured parity is non-affine: its three words add to the removed zero word. -/
theorem puncturedParity_not_affine : (Omega.Not (TernaryXorClosed puncturedParity)) := by
  intro h
  have impossible := h ⟨.zero, .one, .one⟩ ⟨.one, .zero, .one⟩
    ⟨.one, .one, .zero⟩
    (by exact Omega.of_decide_eq_true rfl)
    (by exact Omega.of_decide_eq_true rfl)
    (by exact Omega.of_decide_eq_true rfl)
  exact F2.zero_ne_one impossible.2

/-- Three singleton pinning charts and one genuinely three-party relation. -/
noncomputable def parityChart : Chart → Triple → Prop
  | .c0, s => (Omega.Eq (s.fst) (.one))
  | .c1, s => (Omega.Eq (s.snd.fst) (.one))
  | .c2, s => (Omega.Eq (s.snd.snd) (.one))
  | .c3, s => puncturedParity s

instance (chart : Chart) (s : Triple) : Decidable (parityChart chart s) := by
  cases chart <;> unfold parityChart <;> exact Omega.inferInstance

/-- Consistent assignments after removing each of the four charts. -/
noncomputable def parityPuncture : Chart → Triple
  | .c0 => ⟨.zero, .one, .one⟩
  | .c1 => ⟨.one, .zero, .one⟩
  | .c2 => ⟨.one, .one, .zero⟩
  | .c3 => ⟨.one, .one, .one⟩

/-- All three-chart restrictions of the non-affine system are satisfiable. -/
theorem parity_every_three (omitted chart : Chart) (h : (Omega.Ne (chart) (omitted))) :
    parityChart chart (parityPuncture omitted) := by
  cases omitted <;> cases chart <;> first
    | exact False.elim (h rfl)
    | exact Omega.of_decide_eq_true rfl

/-- Every proper subfamily of the punctured-parity system has a section. -/
theorem parity_every_proper (included : Chart → Prop) (omitted : Chart)
    (missing : (Omega.Not (included omitted))) :
    (Omega.Exists (fun (s : Triple) => ∀ chart, included chart → parityChart chart s)) := by
  refine ⟨parityPuncture omitted, ?_⟩
  intro chart hc
  apply parity_every_three omitted chart
  intro he
  cases he
  exact missing hc

/-- The non-affine four-chart family has no global assignment. -/
theorem parity_no_global (s : Triple) : (Omega.Not ((∀ chart, parityChart chart s))) := by
  intro h
  have ha : (Omega.Eq (s.fst) (.one)) := h .c0
  have hb : (Omega.Eq (s.snd.fst) (.one)) := h .c1
  have hc : (Omega.Eq (s.snd.snd) (.one)) := h .c2
  have no : Not (nae (⟨.one, .one, .one⟩ : Triple)) := F2.zero_ne_one
  exact no (Eq.subst (motive := nae)
    (Eq.map₂ Prod.mk ha (Eq.map₂ Prod.mk hb hc)) (h .c3).2)

/-- No global deterministic shared label factors the non-affine system. -/
theorem parity_no_shared_label_factorization {Label : Type} (label : Label)
    (readA readB readC : Label → F2) :
    (Omega.Not ((∀ chart, parityChart chart ⟨readA label, readB label, readC label⟩))) :=
  parity_no_global _

/-- A second four-chart family uses the full NAE-3SAT relation at its last chart. -/
noncomputable def naeChart : Chart → Triple → Prop
  | .c0, s => (Omega.Eq (s.fst) (.one))
  | .c1, s => (Omega.Eq (s.snd.fst) (.one))
  | .c2, s => (Omega.Eq (s.snd.snd) (.one))
  | .c3, s => nae s

instance (chart : Chart) (s : Triple) : Decidable (naeChart chart s) := by
  cases chart <;> unfold naeChart <;> exact Omega.inferInstance

/-- Each three-chart restriction of the NAE-3SAT family has an exact section. -/
theorem nae_every_three (omitted chart : Chart) (h : (Omega.Ne (chart) (omitted))) :
    naeChart chart (parityPuncture omitted) := by
  cases omitted <;> cases chart <;> first
    | exact False.elim (h rfl)
    | exact Omega.of_decide_eq_true rfl

/-- Every proper chart collection of the NAE-3SAT family has a section. -/
theorem nae_every_proper (included : Chart → Prop) (omitted : Chart)
    (missing : (Omega.Not (included omitted))) :
    (Omega.Exists (fun (s : Triple) => ∀ chart, included chart → naeChart chart s)) := by
  refine ⟨parityPuncture omitted, ?_⟩
  intro chart hc
  apply nae_every_three omitted chart
  intro he
  cases he
  exact missing hc

/-- The full NAE-3SAT four-chart family has no section. -/
theorem nae_no_global (s : Triple) : (Omega.Not ((∀ chart, naeChart chart s))) := by
  intro h
  have ha : (Omega.Eq (s.fst) (.one)) := h .c0
  have hb : (Omega.Eq (s.snd.fst) (.one)) := h .c1
  have hc : (Omega.Eq (s.snd.snd) (.one)) := h .c2
  have no : Not (nae (⟨.one, .one, .one⟩ : Triple)) := F2.zero_ne_one
  exact no (Eq.subst (motive := nae)
    (Eq.map₂ Prod.mk ha (Eq.map₂ Prod.mk hb hc)) (h .c3))

/-- Deterministic shared labels cannot factor the full NAE-3SAT family. -/
theorem nae_no_shared_label_factorization {Label : Type} (label : Label)
    (readA readB readC : Label → F2) :
    (Omega.Not ((∀ chart, naeChart chart ⟨readA label, readB label, readC label⟩))) :=
  nae_no_global _

/-- The hidden bit and a state-dependent failure flag for the primary sensor. -/
structure ReflectiveWorld where
  hidden : Bool
  blind : Bool

/-- A failed primary sensor always returns false. -/
noncomputable def primary (s : ReflectiveWorld) : Bool :=
  Bool.rec s.hidden Bool.false s.blind

/-- An independent backup check returns the hidden bit exactly. -/
noncomputable def backup (s : ReflectiveWorld) : Bool := s.hidden

/-- A self-check exposes the current primary-sensor blind spot. -/
noncomputable def selfCheck (s : ReflectiveWorld) : Bool := s.blind

/-- A Level-1 policy is any deterministic function of its one-bit primary record.
It has no self-check or backup access. This observation restriction is essential. -/
abbrev Level1Policy := Bool → Bool

/-- Both levels store exactly one output bit; no persistent auxiliary memory. -/
noncomputable def memoryBits (_level : Bool) : Nat := 1

/-- The Level-1 output from its primary transcript. -/
noncomputable def level1 (policy : Level1Policy) (s : ReflectiveWorld) : Bool := policy (primary s)

/-- Level 2 routes to the backup exactly when the primary sensor is blind. -/
noncomputable def level2 (s : ReflectiveWorld) : Bool :=
  Bool.rec (primary s) (backup s) (selfCheck s)

/-- Exact memory-size equality of the two observer classes. -/
theorem reflective_equal_memory : (Omega.Eq (memoryBits Omega.Bool.false) (memoryBits
    Omega.Bool.true)) := rfl

/-- The reflective observer is correct in every world. -/
theorem level2_always_correct (s : ReflectiveWorld) : (Omega.Eq (level2 s) (s.hidden)) := by
  rcases s with ⟨hidden, blind⟩
  cases blind <;> rfl

/-- Every Level-1 policy fails in one blind world, while Level 2 succeeds there. -/
theorem reflective_strict_advantage (policy : Level1Policy) :
    (Omega.Exists (fun (s : ReflectiveWorld) => (Omega.And ((Omega.Ne (level1 policy s) (s.hidden)
        )) ((Omega.Eq (level2 s) (s.hidden)))))) := by
  refine ⟨⟨(Omega.Bool.not ((policy Omega.Bool.false))), Omega.Bool.true⟩, ?_,
      level2_always_correct _⟩
  change (Omega.Ne (policy Omega.Bool.false) ((Omega.Bool.not ((policy Omega.Bool.false)))))
  cases policy Omega.Bool.false <;> exact Omega.of_decide_eq_true rfl

/-- Exact total error over the four possible hidden-bit/failure-flag worlds. -/
noncomputable def totalErrors (observer : ReflectiveWorld → Bool) : Nat :=
  (Omega.Nat.add ((Omega.Nat.add ((Omega.Nat.add (errorBit (observer ⟨Omega.Bool.false,
      Omega.Bool.false⟩) Omega.Bool.false) (errorBit (observer ⟨Omega.Bool.true, Omega.Bool.false⟩
      ) Omega.Bool.true))) (errorBit (observer ⟨Omega.Bool.false, Omega.Bool.true⟩)
      Omega.Bool.false))) (errorBit (observer ⟨Omega.Bool.true, Omega.Bool.true⟩) Omega.Bool.true)
      )

/-- Level 2 makes zero errors on the entire four-world space. -/
theorem level2_zero_total_error : (Omega.Eq (totalErrors level2) (0)) := by
  exact Omega.of_decide_eq_true rfl

/-- Every primary-only policy makes at least one error in the four-world space. -/
theorem level1_positive_total_error (policy : Level1Policy) :
    (Omega.Nat.le (1) (totalErrors (level1 policy))) := by
  change (Omega.Nat.le (1) ((Omega.Nat.add ((Omega.Nat.add ((Omega.Nat.add (errorBit (policy
      Omega.Bool.false) Omega.Bool.false) (errorBit (policy Omega.Bool.true) Omega.Bool.true)))
      (errorBit (policy Omega.Bool.false) Omega.Bool.false))) (errorBit (policy Omega.Bool.false)
      Omega.Bool.true))))
  cases policy Omega.Bool.false <;> cases policy Omega.Bool.true <;> exact Omega.of_decide_eq_true
      rfl

/-- A strict finite uniform-accuracy advantage over every Level-1 policy. -/
theorem level2_strict_total_advantage (policy : Level1Policy) :
    (Omega.Nat.lt (totalErrors level2) (totalErrors (level1 policy))) := by
  rw [level2_zero_total_error]
  exact level1_positive_total_error policy

end Omega.SheafObstruction

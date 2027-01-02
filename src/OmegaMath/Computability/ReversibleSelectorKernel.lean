/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.Bool
public import OmegaInit.Data.Nat.Basic
public import OmegaInit.NotationExtra
public import OmegaInit.RCases
public import OmegaMath.Computability.ReversibleRouting

noncomputable section

@[expose] public section

set_option warningAsError true

set_option genInjectivity false

/-!
An ordered selector, its conjugated exchange, and a clocked reversible circuit.
The circuit copies X into Y0 and Z at layer 0, swaps Y0 and V at layer 2,
and uses the identity otherwise. Trapping claims concern nonwrapping layers;
clock wrap is reversible and is deliberately not a permanent causal cut.
-/
namespace Omega.ReversibleSelectorKernel

open Computability.ReversibleRouting (controlledNot)

local instance (n m : Nat) : Decidable (Nat.le n m) := Nat.decLe n m
local instance (n m : Nat) : Decidable (Nat.lt n m) := Nat.decLt n m

/-- Ordered selector: SWAP followed by the response-controlled XOR. -/
noncomputable def J_step (h : Bool) (s : (Omega.Prod (Bool) (Bool))) : (Omega.Prod (Bool) (Bool)) :=
  (Omega.Prod.mk (controlledNot h s.2) (s.1))

noncomputable def J_unstep (h : Bool) (s : (Omega.Prod (Bool) (Bool))) : (Omega.Prod (Bool) (Bool)
    ) :=
  (Omega.Prod.mk (s.2) (controlledNot h s.1))

/-- The inherited past kernel is a different, involutive conjugated exchange. -/
noncomputable def E_step (h : Bool) (s : (Omega.Prod (Bool) (Bool))) : (Omega.Prod (Bool) (Bool)) :=
  (Omega.Prod.mk (controlledNot h s.2) (controlledNot h s.1))

theorem J_unstep_step (h : Bool) (s : (Omega.Prod (Bool) (Bool))) :
    (Omega.Eq (J_unstep h (J_step h s)) (s)) := by
  rcases s with ⟨a,r⟩
  cases h <;> cases a <;> cases r <;> rfl

theorem J_step_unstep (h : Bool) (s : (Omega.Prod (Bool) (Bool))) :
    (Omega.Eq (J_step h (J_unstep h s)) (s)) := by
  rcases s with ⟨a,r⟩
  cases h <;> cases a <;> cases r <;> rfl

theorem E_involution (h : Bool) (s : (Omega.Prod (Bool) (Bool))) : (Omega.Eq (E_step h (E_step h
    s)) (s)) := by
  rcases s with ⟨a,r⟩
  cases h <;> cases a <;> cases r <;> rfl

theorem J_injective (h : Bool) (s t : (Omega.Prod (Bool) (Bool))) (he : (Omega.Eq (J_step h s)
    (J_step h t))) :
    (Omega.Eq (s) (t)) :=
  (J_unstep_step h s).symm.trans ((congrArg (J_unstep h) he).trans (J_unstep_step h t))

theorem J_surjective (h : Bool) (s : (Omega.Prod (Bool) (Bool))) : (Omega.Exists (fun t =>
    (Omega.Eq (J_step h t) (s)))) :=
  ⟨J_unstep h s, J_step_unstep h s⟩

/-- J must not be mistaken for the involutive past kernel. -/
theorem J_not_involution :
    (Omega.Ne (J_step Omega.Bool.true (J_step Omega.Bool.true (Omega.Prod.mk (Omega.Bool.false)
        (Omega.Bool.false)))) ((Omega.Prod.mk (Omega.Bool.false) (Omega.Bool.false)))) := by
      exact Omega.of_decide_eq_true rfl

abbrev Law := (Omega.Prod (Bool) (Bool))

inductive Key where
  | passive | probe0 | probe1 | target0 | target1

/-- The two probe replies identify the law; targets are distinct unqueried keys. -/
noncomputable def reply (h : Law) : Key → Bool
  | .passive => Omega.Bool.false
  | .probe0 => h.1
  | .probe1 => h.2
  | .target0 => h.1
  | .target1 => h.2

structure Acquisition where
  selector : Law
  outgoing : List Bool

/-- Only the committed query replies enter the selector's memory path.
The addressed bath bits are initially clean, as in the source episode. -/
noncomputable def acquire (answer : Key → Bool) (q0 q1 : Key) (old : Law)
    (prefixOutgoing : List Bool) : Acquisition :=
  let first := J_step (answer q0) (Omega.Prod.mk (old.1) (Omega.Bool.false))
  let second := J_step (answer q1) (Omega.Prod.mk (old.2) (Omega.Bool.false))
  ⟨(Omega.Prod.mk (first.1) (second.1)),(Omega.List.append (prefixOutgoing) ((Omega.List.cons
      (first.2) ((Omega.List.cons (second.2) (Omega.List.nil))))))⟩

noncomputable def active (h : Law) (old : Law) (past : List Bool) : Acquisition :=
  acquire (reply h) .probe0 .probe1 old past

noncomputable def passive (h : Law) (old : Law) (past : List Bool) : Acquisition :=
  acquire (reply h) .passive .passive old past

/-- Arbitrary old selector bits are emitted unchanged, not erased for free. -/
theorem outgoing_eq_old (answer : Key → Bool) (q0 q1 : Key) (old : Law)
    (past : List Bool) :
    (Omega.Eq ((acquire answer q0 q1 old past).outgoing) ((Omega.List.append (past)
        ((Omega.List.cons (old.1) ((Omega.List.cons (old.2) (Omega.List.nil)))))))) := rfl

/-- Exact bit-for-bit equality, stronger than equality of lengths or Hamming weights. -/
theorem paired_outgoing_bit_identical (h old : Law) (past : List Bool) :
    (Omega.Eq ((active h old past).outgoing) ((passive h old past).outgoing)) := rfl

theorem paired_write_counts_equal (h old : Law) (past : List Bool) :
    (Omega.Eq ((active h old past).outgoing.length) ((passive h old past).outgoing.length)) := rfl

theorem active_recovers_law (h old : Law) (past : List Bool) :
    (Omega.Eq ((active h old past).selector) (h)) := by
  rcases h with ⟨h0,h1⟩
  cases h0 <;> cases h1 <;> rfl

theorem passive_selector_blank (h old : Law) (past : List Bool) :
    (Omega.Eq ((passive h old past).selector) ((Omega.Prod.mk (Omega.Bool.false)
        (Omega.Bool.false)))) := rfl

/-- The predictor reads the acquired selector, never the immutable law register. -/
noncomputable def predict (learned : Law) : Key → Bool
  | .passive => Omega.Bool.false
  | .probe0 => learned.1
  | .probe1 => learned.2
  | .target0 => learned.1
  | .target1 => learned.2

noncomputable def activeQueries : List Key := (Omega.List.cons (.probe0) ((Omega.List.cons
    (.probe1) (Omega.List.nil))))

theorem exactly_two_active_probes : (Omega.Eq (activeQueries.length) (2)) := rfl

private theorem reject_cons {A : Type} (x a : A) (xs : List A)
    (different : Ne x a) (absent : Not (List.Mem x xs)) :
    Not (List.Mem x (List.cons a xs)) :=
  fun h => List.Mem.casesOn
    (motive := fun ys _ => Eq ys (List.cons a xs) → False) h
    (fun _ equality => different (congrArg (fun ys => List.headD ys a) equality))
    (fun _ {_} membership equality => absent
      (Eq.subst (motive := fun ys => List.Mem x ys)
        (congrArg List.tail equality) membership)) rfl

theorem target0_unqueried : (Omega.Not ((Omega.Membership.mem (activeQueries) (Key.target0)))) :=
  reject_cons Key.target0 Key.probe0 (List.cons Key.probe1 List.nil)
    (fun h => Key.noConfusion h)
    (reject_cons Key.target0 Key.probe1 List.nil (fun h => Key.noConfusion h)
      List.not_mem_nil)

theorem target1_unqueried : (Omega.Not ((Omega.Membership.mem (activeQueries) (Key.target1)))) :=
  reject_cons Key.target1 Key.probe0 (List.cons Key.probe1 List.nil)
    (fun h => Key.noConfusion h)
    (reject_cons Key.target1 Key.probe1 List.nil (fun h => Key.noConfusion h)
      List.not_mem_nil)

theorem active_unqueried_targets_correct (h old : Law) (past : List Bool) :
    (Omega.And ((Omega.Eq (predict (active h old past).selector .target0) (reply h .target0)))
        ((Omega.Eq (predict (active h old past).selector .target1) (reply h .target1)))) := by
  rw [active_recovers_law]
  exact ⟨rfl,rfl⟩

noncomputable def hit (prediction truth : Law) : Nat := ite (Eq prediction truth) 1 0

noncomputable def fourHits (prediction : Law → Law) : Nat :=
  (Omega.Nat.add ((Omega.Nat.add ((Omega.Nat.add (hit (prediction (Omega.Prod.mk
      (Omega.Bool.false) (Omega.Bool.false))) (Omega.Prod.mk (Omega.Bool.false) (Omega.Bool.false)
      )) (hit (prediction (Omega.Prod.mk (Omega.Bool.false) (Omega.Bool.true))) (Omega.Prod.mk
      (Omega.Bool.false) (Omega.Bool.true))))) (hit (prediction (Omega.Prod.mk (Omega.Bool.true)
      (Omega.Bool.false))) (Omega.Prod.mk (Omega.Bool.true) (Omega.Bool.false))))) (hit
      (prediction (Omega.Prod.mk (Omega.Bool.true) (Omega.Bool.true))) (Omega.Prod.mk
      (Omega.Bool.true) (Omega.Bool.true))))

theorem active_four_of_four (old : Law) (past : List Bool) :
    (Omega.Eq (fourHits (fun h => (active h old past).selector)) (4)) := by
  cases old with
  | mk a0 a1 => cases a0 <;> cases a1 <;> rfl

theorem common_guess_one_of_four (guess : Law) : (Omega.Eq (fourHits (fun _ => guess)) (1)) := by
  rcases guess with ⟨a,b⟩
  cases a <;> cases b <;> rfl

/-- Every transcript-only deterministic policy has exactly one hit out of four
when the whole past transcript agrees in all four rival laws. -/
theorem every_passive_one_of_four {Transcript : Type}
    (history : Law → Transcript) (policy : Transcript → Law)
    (same : ∀ h, (Omega.Eq (history h) (history (Omega.Prod.mk (Omega.Bool.false)
        (Omega.Bool.false))))) :
    (Omega.Eq (fourHits (fun h => policy (history h))) (1)) := by
  change (Omega.Eq ((Omega.Nat.add ((Omega.Nat.add ((Omega.Nat.add (hit (policy (history
      (Omega.Prod.mk (Omega.Bool.false) (Omega.Bool.false)))) (Omega.Prod.mk (Omega.Bool.false)
      (Omega.Bool.false))) (hit (policy (history (Omega.Prod.mk (Omega.Bool.false)
      (Omega.Bool.true)))) (Omega.Prod.mk (Omega.Bool.false) (Omega.Bool.true))))) (hit (policy
      (history (Omega.Prod.mk (Omega.Bool.true) (Omega.Bool.false)))) (Omega.Prod.mk
      (Omega.Bool.true) (Omega.Bool.false))))) (hit (policy (history (Omega.Prod.mk
      (Omega.Bool.true) (Omega.Bool.true)))) (Omega.Prod.mk (Omega.Bool.true) (Omega.Bool.true))))
      ) (1))
  rw [same (Omega.Prod.mk (Omega.Bool.false) (Omega.Bool.true)), same (Omega.Prod.mk
      (Omega.Bool.true) (Omega.Bool.false)), same (Omega.Prod.mk (Omega.Bool.true)
      (Omega.Bool.true))]
  exact common_guess_one_of_four (policy (history (Omega.Prod.mk (Omega.Bool.false)
      (Omega.Bool.false))))

/-- Exact minimax ceiling in integer hit-count form: at most one of four laws. -/
theorem passive_minimax_hit_ceiling {Transcript : Type}
    (history : Law → Transcript) (policy : Transcript → Law)
    (same : ∀ h, (Omega.Eq (history h) (history (Omega.Prod.mk (Omega.Bool.false)
        (Omega.Bool.false))))) :
    (Omega.Nat.le (fourHits (fun h => policy (history h))) (1)) := by
  rw [every_passive_one_of_four history policy same]
  exact Nat.le_refl 1

structure FiveBits where
  X : Bool
  Y0 : Bool
  Y1 : Bool
  Z : Bool
  V : Bool

noncomputable def copyLayer (s : FiveBits) : FiveBits :=
  ⟨s.X,controlledNot s.X s.Y0,s.Y1,controlledNot s.X s.Z,s.V⟩

noncomputable def hideLayer (s : FiveBits) : FiveBits := ⟨s.X,s.V,s.Y1,s.Z,s.Y0⟩

theorem copyLayer_involution (s : FiveBits) : (Omega.Eq (copyLayer (copyLayer s)) (s)) := by
  rcases s with ⟨x,y0,y1,z,v⟩
  cases x <;> cases y0 <;> cases z <;> rfl

theorem hideLayer_involution (s : FiveBits) : (Omega.Eq (hideLayer (hideLayer s)) (s)) := by
  cases s
  rfl

/-- Arbitrarily late nonwrapping layers are identity; the unique cross-cut layer is zero. -/
noncomputable def layerAt (t : Nat) (s : FiveBits) : FiveBits :=
  ite (Eq t 0) (copyLayer s) (ite (Eq t 2) (hideLayer s) s)

theorem every_layer_reversible (t : Nat) (s : FiveBits) : (Omega.Eq (layerAt t (layerAt t s)) (s))
    := by
  unfold layerAt
  refine dite (Omega.Eq (t) (0)) (fun h0 => ?_) (fun h0 => ?_)
  next =>
    rw [ite_eq_left h0, ite_eq_left h0]
    exact copyLayer_involution s
  next =>
    rw [ite_eq_right h0, ite_eq_right h0]
    refine dite (Omega.Eq (t) (2)) (fun h2 => ?_) (fun h2 => ?_)
    next =>
      rw [ite_eq_left h2, ite_eq_left h2]
      exact hideLayer_involution s
    next =>
      rw [ite_eq_right h2, ite_eq_right h2]

theorem exterior_layer_invariant (t : Nat) (ht : (Omega.Nat.le (1) (t))) (s : FiveBits) :
    (Omega.Eq ((layerAt t s).Z) (s.Z)) := by
  have hn : (Omega.Ne (t) (0)) := by
    intro he
    rw [he] at ht
    exact Nat.not_succ_le_zero 0 ht
  unfold layerAt
  rw [ite_eq_right hn]
  refine dite (Omega.Eq (t) (2)) (fun h2 => ?_) (fun h2 => ?_)
  next =>
    rw [ite_eq_left h2]
    rfl
  next =>
    rw [ite_eq_right h2]

/-- Every finite sequence of subsequent nonwrapping layers. -/
noncomputable def runFrom (start : Nat) : Nat → FiveBits → FiveBits
  | 0, s => s
  | Nat.succ k, s => layerAt ((Omega.Nat.add (start) (k))) (runFrom start k s)

/-- The causal-cut property holds on all 32 states, for any number of later layers. -/
theorem exterior_all_subsequent_layers (start : Nat) (hs : (Omega.Nat.le (1) (start)))
    (k : Nat) (s : FiveBits) : (Omega.Eq ((runFrom start k s).Z) (s.Z)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (exterior_layer_invariant ((Omega.Nat.add (start) (k)))
      (Nat.le_trans hs (Nat.le_add_right start k)) _).trans ih

noncomputable def ClosedFrom (t : Nat) : Prop := ∀ k s, (Omega.Eq ((runFrom t k s).Z) (s.Z))

noncomputable def initial (x : Bool) : FiveBits := ⟨x,Omega.Bool.false,Omega.Bool.false,
    Omega.Bool.false,Omega.Bool.false⟩

theorem trap_time_one : ClosedFrom 1 := exterior_all_subsequent_layers 1 (Nat.le_refl 1)

theorem not_trapped_at_zero : (Omega.Not (ClosedFrom 0)) := by
  intro h
  have he := h 1 (initial Omega.Bool.true)
  exact Bool.noConfusion he

theorem exact_trap_threshold : (Omega.And (ClosedFrom 1) ((Omega.Not (ClosedFrom 0)))) :=
  ⟨trap_time_one,not_trapped_at_zero⟩

noncomputable def evolve : Nat → FiveBits → FiveBits
  | 0, s => s
  | Nat.succ t, s => layerAt t (evolve t s)

noncomputable def shell (s : FiveBits) : (Omega.Prod (Bool) (Bool)) := (Omega.Prod.mk (s.Y0) (s.Y1))

theorem shell_early_recovers (x : Bool) (t : Nat) (ht : (Omega.Or ((Omega.Eq (t) (1))) ((Omega.Eq
    (t) (2))))) :
    (Omega.Eq (shell (evolve t (initial x))) ((Omega.Prod.mk (x) (Omega.Bool.false)))) := by
  cases ht with
  | inl h => cases h; cases x <;> rfl
  | inr h => cases h; cases x <;> rfl

theorem shell_hidden (x : Bool) (t : Nat) (ht : (Omega.Or ((Omega.Eq (t) (3))) ((Omega.Or
    ((Omega.Eq (t) (4))) ((Omega.Eq (t) (5))))))) :
    (Omega.Eq (shell (evolve t (initial x))) ((Omega.Prod.mk (Omega.Bool.false) (Omega.Bool.false)
        ))) := by
  cases ht with
  | inl h => cases h; cases x <;> rfl
  | inr h => cases h with
    | inl h => cases h; cases x <;> rfl
    | inr h => cases h; cases x <;> rfl

theorem shell_hidden_independent (x y : Bool) (t : Nat) (ht : (Omega.Or ((Omega.Eq (t) (3)))
    ((Omega.Or ((Omega.Eq (t) (4))) ((Omega.Eq (t) (5))))))) :
    (Omega.Eq (shell (evolve t (initial x))) (shell (evolve t (initial y)))) :=
  (shell_hidden x t ht).trans (shell_hidden y t ht).symm

/-- All deterministic experiments depending only on the current shell have equal output. -/
theorem every_shell_only_readout_hidden {Output : Type} (readout : ((Omega.Prod (Bool) (Bool))) →
    Output)
    (x y : Bool) (t : Nat) (ht : (Omega.Or ((Omega.Eq (t) (3))) ((Omega.Or ((Omega.Eq (t) (4)))
        ((Omega.Eq (t) (5))))))) :
    (Omega.Eq (readout (shell (evolve t (initial x)))) (readout (shell (evolve t (initial y))))) :=
  congrArg readout (shell_hidden_independent x y t ht)

theorem not_hidden_at_one : (Omega.Ne (shell (evolve 1 (initial Omega.Bool.false))) (shell (evolve
    1 (initial Omega.Bool.true)))) := by
  exact Omega.of_decide_eq_true rfl

theorem not_hidden_at_two : (Omega.Ne (shell (evolve 2 (initial Omega.Bool.false))) (shell (evolve
    2 (initial Omega.Bool.true)))) := by
  exact Omega.of_decide_eq_true rfl

theorem strict_threshold_separation : (Omega.Nat.lt (1) (3)) := by exact Omega.of_decide_eq_true rfl

/-- The six observation times in the specified nonwrapping episode. -/
inductive EpisodeTime where
  | t0 | t1 | t2 | t3 | t4 | t5

noncomputable def episodeValue : EpisodeTime → Nat
  | .t0 => 0 | .t1 => 1 | .t2 => 2 | .t3 => 3 | .t4 => 4 | .t5 => 5

/-- Concealment is persistent through the end of the allowed finite episode,
and the threshold is constrained to lie at or after formation of the causal cut. -/
noncomputable def ConcealedFrom (t : EpisodeTime) : Prop :=
  (Omega.And ((Omega.Nat.le (1) (episodeValue t))) (∀ later, (Omega.Nat.le (episodeValue t)
      (episodeValue later)) → ∀ x y,
    (Omega.Eq (shell (evolve (episodeValue later) (initial x))) (shell (evolve (episodeValue
        later) (initial y))))))

theorem concealed_from_three : ConcealedFrom .t3 := by
  refine ⟨by exact Omega.of_decide_eq_true rfl, ?_⟩
  intro later hl x y
  cases later with
  | t0 =>
    exact False.elim ((by exact Omega.of_decide_eq_true rfl : (Omega.Not ((Omega.Nat.le (3) (0))))
        ) hl)
  | t1 =>
    exact False.elim ((by exact Omega.of_decide_eq_true rfl : (Omega.Not ((Omega.Nat.le (3) (1))))
        ) hl)
  | t2 =>
    exact False.elim ((by exact Omega.of_decide_eq_true rfl : (Omega.Not ((Omega.Nat.le (3) (2))))
        ) hl)
  | t3 => exact shell_hidden_independent x y 3 (.inl rfl)
  | t4 => exact shell_hidden_independent x y 4 (.inr (.inl rfl))
  | t5 => exact shell_hidden_independent x y 5 (.inr (.inr rfl))

theorem not_concealed_from_zero : (Omega.Not (ConcealedFrom .t0)) := by
  intro h
  exact Nat.not_succ_le_zero 0 h.1

theorem not_concealed_from_one : (Omega.Not (ConcealedFrom .t1)) := by
  intro h
  exact not_hidden_at_one (h.2 .t1 (Nat.le_refl 1) Omega.Bool.false Omega.Bool.true)

theorem not_concealed_from_two : (Omega.Not (ConcealedFrom .t2)) := by
  intro h
  exact not_hidden_at_two (h.2 .t2 (Nat.le_refl 2) Omega.Bool.false Omega.Bool.true)

/-- Formation is exactly at one, while persistent shell concealment first occurs at three. -/
theorem exact_horizon_vs_concealment :
    (Omega.And (ClosedFrom 1) ((Omega.And ((Omega.Not (ClosedFrom 0))) ((Omega.And (ConcealedFrom
        .t3) ((Omega.And ((Omega.Not (ConcealedFrom .t0))) ((Omega.And ((Omega.Not (ConcealedFrom
        .t1))) ((Omega.And ((Omega.Not (ConcealedFrom .t2))) ((Omega.Nat.lt (1) (3))))))))))))))
        :=
  ⟨trap_time_one,not_trapped_at_zero,concealed_from_three,
    not_concealed_from_zero,not_concealed_from_one,not_concealed_from_two,
    strict_threshold_separation⟩

inductive Clock where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7

noncomputable def next : Clock → Clock
  | .c0 => .c1 | .c1 => .c2 | .c2 => .c3 | .c3 => .c4
  | .c4 => .c5 | .c5 => .c6 | .c6 => .c7 | .c7 => .c0

noncomputable def previous : Clock → Clock
  | .c0 => .c7 | .c1 => .c0 | .c2 => .c1 | .c3 => .c2
  | .c4 => .c3 | .c5 => .c4 | .c6 => .c5 | .c7 => .c6

noncomputable def clockValue : Clock → Nat
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3
  | .c4 => 4 | .c5 => 5 | .c6 => 6 | .c7 => 7

theorem previous_next (t : Clock) : (Omega.Eq (previous (next t)) (t)) := by cases t <;> rfl

theorem next_previous (t : Clock) : (Omega.Eq (next (previous t)) (t)) := by cases t <;> rfl

structure ClockedState where
  clock : Clock
  bits : FiveBits

noncomputable def clockedStep (s : ClockedState) : ClockedState :=
  ⟨next s.clock,layerAt (clockValue s.clock) s.bits⟩

noncomputable def clockedUnstep (s : ClockedState) : ClockedState :=
  ⟨previous s.clock,layerAt (clockValue (previous s.clock)) s.bits⟩

theorem clocked_unstep_step (s : ClockedState) : (Omega.Eq (clockedUnstep (clockedStep s)) (s)) :=
    by
  rcases s with ⟨t,b⟩
  change (Omega.Eq ((⟨previous (next t),layerAt (clockValue (previous (next t)))
    (layerAt (clockValue t) b)⟩ : ClockedState)) (⟨t,b⟩))
  rw [previous_next, every_layer_reversible]

theorem clocked_step_unstep (s : ClockedState) : (Omega.Eq (clockedStep (clockedUnstep s)) (s)) :=
    by
  rcases s with ⟨t,b⟩
  change (Omega.Eq ((⟨next (previous t),layerAt (clockValue (previous t))
    (layerAt (clockValue (previous t)) b)⟩ : ClockedState)) (⟨t,b⟩))
  rw [next_previous, every_layer_reversible]

/-- The full clocked update is a permutation on all 8×32 states, including wrap. -/
theorem clocked_bijective :
    (Omega.And ((∀ s, (Omega.Eq (clockedUnstep (clockedStep s)) (s)))) ((∀ s, (Omega.Eq
        (clockedStep (clockedUnstep s)) (s))))) :=
  ⟨clocked_unstep_step,clocked_step_unstep⟩

/-- Iterating the autonomous clocked permutation. -/
noncomputable def clockedIterate : Nat → ClockedState → ClockedState
  | 0, s => s
  | Nat.succ t, s => clockedStep (clockedIterate t s)

noncomputable def episodeClock : EpisodeTime → Clock
  | .t0 => .c0 | .t1 => .c1 | .t2 => .c2
  | .t3 => .c3 | .t4 => .c4 | .t5 => .c5

/-- The natural-time concealment episode is exactly the nonwrapping prefix
of the full reversible clocked circuit, not a different transition system. -/
theorem clocked_episode_agrees (t : EpisodeTime) (x : Bool) :
    (Omega.Eq (clockedIterate (episodeValue t) ⟨.c0,initial x⟩) (⟨episodeClock t,evolve
        (episodeValue t) (initial x)⟩)) := by
  cases t <;> cases x <;> rfl

end Omega.ReversibleSelectorKernel

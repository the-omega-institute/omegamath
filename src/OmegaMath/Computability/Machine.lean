/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.FiniteOrbit
public import OmegaMath.Arithmetic.Monotone

/-!
Omega original.

Pointed machines: a start state and a step that emits one item and then stops or hands over the
next state. Unfolding a machine gives its readout, a finite or infinite sequence of items. Two
machines are compared by their items at every index, never by equality of functions.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- A machine with items in `O` and states in `S`: a start state, and a step that sends a state to
an item together with the next state, or with `none` if the machine stops after that item. -/
structure Machine (O : Type u) (S : Type v) where
  start : S
  step : S → Prod O (Option S)

namespace Machine

/-! ### Unfolding a machine -/

/-- The item emitted in the state `s`. -/
def output {O : Type u} {S : Type v} (M : Machine O S) (s : S) : O := (M.step s).fst

/-- The state after `s`, or `none` if the machine stops in `s`. -/
def next {O : Type u} {S : Type v} (M : Machine O S) (s : S) : Option S := (M.step s).snd

/-- One step from a state, where a stopped machine stays stopped. -/
def advance {O : Type u} {S : Type v} (M : Machine O S) (x : Option S) : Option S :=
  Option.rec (motive := fun _ => Option S) Option.none M.next x

/-- The state in which item `k` is emitted, or `none` if the machine has stopped before. -/
def state {O : Type u} {S : Type v} (M : Machine O S) (k : Nat) : Option S :=
  FiniteOrbit.orbit M.advance (Option.some M.start) k

/-- Item `k` of the machine, or `none` if the machine has stopped before. -/
def readout {O : Type u} {S : Type v} (M : Machine O S) (k : Nat) : Option O :=
  Option.map M.output (M.state k)

/-- The machine with the same steps and the start state `s`. -/
def startAt {O : Type u} {S : Type v} (M : Machine O S) (s : S) : Machine O S := ⟨s, M.step⟩

/-- The machine never stops: every index has an item. Only the states reached from the start
state matter. -/
def Productive {O : Type u} {S : Type v} (M : Machine O S) : Prop :=
  ∀ k, Not (Eq (M.readout k) Option.none)

/-- The machine emits exactly the items `f 0, f 1, …` and never stops. -/
def Reads {O : Type u} {S : Type v} (M : Machine O S) (f : Nat → O) : Prop :=
  ∀ k, Eq (M.readout k) (Option.some (f k))

/-- A present option is not `none`. -/
theorem some_ne_none {A : Type u} {a : A} (h : Eq (Option.some a) Option.none) : False :=
  Eq.mp (congrArg (fun o => Option.rec (motive := fun _ => Prop) False (fun _ => True) o) h)
    True.intro

/-- An option is `none` or has an entry. -/
theorem option_cases {A : Type u} (x : Option A) :
    Or (Eq x Option.none) (Exists (fun a => Eq x (Option.some a))) :=
  Option.rec (motive := fun x => Or (Eq x Option.none) (Exists (fun a => Eq x (Option.some a))))
    (Or.inl rfl) (fun a => Or.inr (Exists.intro a rfl)) x

private theorem map_eq_none_iff {A : Type u} {B : Type v} (g : A → B) (x : Option A) :
    Iff (Eq (Option.map g x) Option.none) (Eq x Option.none) :=
  Option.rec (motive := fun x => Iff (Eq (Option.map g x) Option.none) (Eq x Option.none))
    (Iff.intro (fun _ => rfl) (fun _ => rfl))
    (fun _ => Iff.intro (fun h => False.elim (some_ne_none h))
      (fun h => False.elim (some_ne_none h))) x

/-- The machine has an item at `k` exactly when it is still in some state at `k`. -/
theorem readout_eq_none_iff {O : Type u} {S : Type v} (M : Machine O S) (k : Nat) :
    Iff (Eq (M.readout k) Option.none) (Eq (M.state k) Option.none) :=
  map_eq_none_iff M.output (M.state k)

/-- A machine is productive exactly when every state it reaches from its start has a next state.
Other states may stop. -/
theorem productive_iff {O : Type u} {S : Type v} (M : Machine O S) :
    Iff M.Productive (∀ k s, Eq (M.state k) (Option.some s) → Not (Eq (M.next s) Option.none)) :=
  Iff.intro
    (fun h k _ hs stop => h k.succ ((M.readout_eq_none_iff k.succ).mpr
      ((congrArg M.advance hs).trans stop)))
    (fun h k e => Nat.rec (motive := fun k => Not (Eq (M.state k) Option.none)) some_ne_none
      (fun k ih => (option_cases (M.state k)).elim (fun g => False.elim (ih g))
        (fun g => g.elim (fun s hs e => h k s hs ((congrArg M.advance hs).symm.trans e)))) k
      ((M.readout_eq_none_iff k).mp e))

/-- Once a machine has stopped it stays stopped. -/
theorem readout_none_of_le {O : Type u} {S : Type v} (M : Machine O S) {k m : Nat}
    (l : Nat.le k m) (h : Eq (M.readout k) Option.none) : Eq (M.readout m) Option.none :=
  (M.readout_eq_none_iff m).mpr (Nat.le.rec
    (motive := fun m _ => Eq (M.state m) Option.none) ((M.readout_eq_none_iff k).mp h)
    (fun _ ih => congrArg M.advance ih) l)

private theorem orbit_none {O : Type u} {S : Type v} (M : Machine O S) (k : Nat) :
    Eq (FiniteOrbit.orbit M.advance Option.none k) Option.none :=
  Nat.rec (motive := fun k => Eq (FiniteOrbit.orbit M.advance Option.none k) Option.none) rfl
    (fun _ ih => congrArg M.advance ih) k

/-- Running a machine for `m` steps and then restarting it in the state reached gives the later
states of the machine. -/
theorem state_startAt {O : Type u} {S : Type v} (M : Machine O S) {m : Nat} {s : S}
    (h : Eq (M.state m) (Option.some s)) (k : Nat) :
    Eq ((M.startAt s).state k) (M.state (m.add k)) :=
  (congrArg (fun x => FiniteOrbit.orbit M.advance x k) h.symm).trans
    (FiniteOrbit.orbit_add M.advance (Option.some M.start) m k).symm

/-- The items after the first are the items of the machine started in the next state, if there is
one. -/
theorem readout_startAt_succ {O : Type u} {S : Type v} (M : Machine O S) (s : S) (k : Nat) :
    Eq ((M.startAt s).readout k.succ)
      (Option.rec (motive := fun _ => Option O) Option.none (fun t => (M.startAt t).readout k)
        (M.next s)) :=
  have shift : Eq ((M.startAt s).state k.succ) (FiniteOrbit.orbit M.advance (M.next s) k) :=
    Nat.rec (motive := fun k => Eq ((M.startAt s).state k.succ)
      (FiniteOrbit.orbit M.advance (M.next s) k)) rfl (fun _ ih => congrArg M.advance ih) k
  (congrArg (Option.map M.output) shift).trans
    (Option.rec (motive := fun x => Eq (Option.map M.output (FiniteOrbit.orbit M.advance x k))
        (Option.rec (motive := fun _ => Option O) Option.none
          (fun t => (M.startAt t).readout k) x))
      (congrArg (Option.map M.output) (orbit_none M k)) (fun _ => rfl) (M.next s))

/-! ### Streams and machines -/

/-- Every sequence as a machine: the state is the index, the step at `k` emits `f k` and hands over
`k + 1`. -/
def ofStream {O : Type u} (f : Nat → O) : Machine O Nat :=
  ⟨Nat.zero, fun k => Prod.mk (f k) (Option.some k.succ)⟩

/-- **Every sequence is the readout of a machine.** The machine of `f` emits `f k` at index `k`. -/
theorem reads_ofStream {O : Type u} (f : Nat → O) : (ofStream f).Reads f := fun k =>
  congrArg (Option.map (ofStream f).output)
    (Nat.rec (motive := fun k => Eq ((ofStream f).state k) (Option.some k)) rfl
      (fun _ ih => congrArg (ofStream f).advance ih) k)

/-- The entry of an option that is not `none`. -/
def valueOf {A : Type u} (x : Option A) : Not (Eq x Option.none) → A :=
  Option.rec (motive := fun x => Not (Eq x Option.none) → A) (fun h => False.elim (h rfl))
    (fun a _ => a) x

/-- An option that is not `none` consists of its entry. -/
theorem some_valueOf {A : Type u} (x : Option A) :
    ∀ h : Not (Eq x Option.none), Eq x (Option.some (valueOf x h)) :=
  Option.rec (motive := fun x => ∀ h : Not (Eq x Option.none), Eq x (Option.some (valueOf x h)))
    (fun h => False.elim (h rfl)) (fun _ _ => rfl) x

/-- The sequence of items of a machine that never stops. -/
def stream {O : Type u} {S : Type v} (M : Machine O S) (h : M.Productive) : Nat → O :=
  fun k => valueOf (M.readout k) (h k)

/-- A machine that never stops reads out its sequence of items. -/
theorem reads_stream {O : Type u} {S : Type v} (M : Machine O S) (h : M.Productive) :
    M.Reads (M.stream h) := fun k => some_valueOf (M.readout k) (h k)

/-- A machine never stops exactly when it reads out some sequence. -/
theorem productive_iff_reads {O : Type u} {S : Type v} (M : Machine O S) :
    Iff M.Productive (Exists (fun f => M.Reads f)) :=
  Iff.intro (fun h => Exists.intro (M.stream h) (M.reads_stream h))
    (fun h => h.elim (fun _ hf k e => some_ne_none ((hf k).symm.trans e)))

/-- A machine reads out at most one sequence, compared index by index. -/
theorem reads_unique {O : Type u} {S : Type v} {M : Machine O S} {f g : Nat → O} (hf : M.Reads f)
    (hg : M.Reads g) (k : Nat) : Eq (f k) (g k) :=
  Option.some.inj ((hf k).symm.trans (hg k))

/-- From a sequence to its machine and back: every index keeps its value. -/
theorem stream_ofStream {O : Type u} (f : Nat → O) (h : (ofStream f).Productive) (k : Nat) :
    Eq ((ofStream f).stream h k) (f k) :=
  reads_unique (reads_stream (ofStream f) h) (reads_ofStream f) k

/-- From a machine that never stops to its sequence and back: every index keeps its item. -/
theorem readout_ofStream_stream {O : Type u} {S : Type v} (M : Machine O S) (h : M.Productive)
    (k : Nat) : Eq ((ofStream (M.stream h)).readout k) (M.readout k) :=
  (reads_ofStream (M.stream h) k).trans (M.reads_stream h k).symm

/-- **Which partial sequences are readouts.** A sequence of possibly missing items is the readout
of a machine on the natural numbers exactly when its first item is present and no item follows a
missing one. -/
theorem exists_readout_iff {O : Type u} (r : Nat → Option O) :
    Iff (Exists (fun M : Machine O Nat => ∀ k, Eq (M.readout k) (r k)))
      (And (Not (Eq (r Nat.zero) Option.none))
        (∀ k, Eq (r k) Option.none → Eq (r k.succ) Option.none)) :=
  Iff.intro
    (fun h => h.elim (fun M hM => And.intro
      (fun e => some_ne_none ((hM Nat.zero).trans e))
      (fun k e => (hM k.succ).symm.trans
        (M.readout_none_of_le (Nat.le_succ k) ((hM k).trans e)))))
    (fun h => (option_cases (r Nat.zero)).elim (fun e => False.elim (h.left e))
      (fun first => first.elim (fun o ho =>
        let M : Machine O Nat := ⟨Nat.zero, fun k => Prod.mk ((r k).getD o)
          (Option.map (fun _ => k.succ) (r k.succ))⟩
        have states : ∀ k, Eq (M.state k) (Option.map (fun _ => k) (r k)) := fun k =>
          Nat.rec (motive := fun k => Eq (M.state k) (Option.map (fun _ => k) (r k)))
            (congrArg (Option.map (fun _ => Nat.zero)) ho).symm
            (fun k ih => (congrArg M.advance ih).trans ((option_cases (r k)).elim
              (fun e => (congrArg (fun x => M.advance (Option.map (fun _ => k) x)) e).trans
                (congrArg (Option.map (fun _ => k.succ)) (h.right k e)).symm)
              (fun e => e.elim (fun _ ha =>
                congrArg (fun x => M.advance (Option.map (fun _ => k) x)) ha)))) k
        Exists.intro M (fun k => (congrArg (Option.map M.output) (states k)).trans
          (Option.rec (motive := fun x => Eq (r k) x →
              Eq (Option.map M.output (Option.map (fun _ => k) x)) x)
            (fun _ => rfl)
            (fun _ e => congrArg (fun x : Option O => Option.some (x.getD o)) e)
            (r k) rfl)))))

/-- Every machine, on whatever states, has the readout of a machine on the natural numbers. -/
theorem exists_natural_machine {O : Type u} {S : Type v} (M : Machine O S) :
    Exists (fun N : Machine O Nat => ∀ k, Eq (N.readout k) (M.readout k)) :=
  (exists_readout_iff M.readout).mpr (And.intro some_ne_none
    (fun k => M.readout_none_of_le (Nat.le_succ k)))

end Machine

end Omega

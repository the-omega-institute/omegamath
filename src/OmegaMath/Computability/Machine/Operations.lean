/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.Machine

/-!
Omega original.

Operations on machines through their states: an operation on the items, the pair of two machines,
a later start, and reading a machine at chosen indices. The readout of each result is the
operation index by index.
-/

noncomputable section

@[expose] public section

namespace Omega.Machine

open Omega

/-! ### One machine -/

/-- The machine with the same states that emits `g` of every item. -/
def post {O : Type u} {Q : Type v} {S : Type w} (g : O → Q) (M : Machine O S) : Machine Q S :=
  ⟨M.start, fun s => Prod.mk (g (M.output s)) (M.next s)⟩

/-- Applying `g` to the items applies it to every present entry of the readout. -/
theorem readout_post {O : Type u} {Q : Type v} {S : Type w} (g : O → Q) (M : Machine O S)
    (k : Nat) : Eq ((post g M).readout k) (Option.map g (M.readout k)) :=
  Option.rec (motive := fun x => Eq (Option.map (post g M).output x)
    (Option.map g (Option.map M.output x))) rfl (fun _ => rfl) (M.state k)

/-- If a machine reads out `f`, applying `g` to the items gives a machine that reads out
`g (f k)`. -/
theorem reads_post {O : Type u} {Q : Type v} {S : Type w} (g : O → Q) {M : Machine O S}
    {f : Nat → O} (h : M.Reads f) : (post g M).Reads (fun k => g (f k)) := fun k =>
  (readout_post g M k).trans (congrArg (Option.map g) (h k))

/-- The machine that starts in the state reached after `m` steps and has the same steps. If the
machine has stopped by then, the start is left unchanged. -/
def skip {O : Type u} {S : Type v} (m : Nat) (M : Machine O S) : Machine O S :=
  M.startAt ((M.state m).getD M.start)

/-- **A later start.** If the machine still has an item at `m`, starting it `m` steps later gives at
index `k` its item at index `k + m`, or none if there is no such item. -/
theorem readout_skip {O : Type u} {S : Type v} (M : Machine O S) {m : Nat}
    (h : Not (Eq (M.readout m) Option.none)) (k : Nat) :
    Eq ((skip m M).readout k) (M.readout (k.add m)) :=
  (Option.eq_none_or_eq_some (M.state m)).elim
    (fun e => False.elim (h ((M.readout_eq_none_iff m).mpr e)))
    (fun e => e.elim (fun _ hs => congrArg (Option.map M.output)
      ((congrArg (fun x : Option S => (M.startAt (x.getD M.start)).state k) hs).trans
        ((M.state_startAt hs k).trans (congrArg M.state (Nat.add_comm m k))))))

/-- A machine that reads out `f` reads out `f (k + m)` after `m` skipped steps. -/
theorem reads_skip {O : Type u} {S : Type v} {M : Machine O S} {f : Nat → O} (h : M.Reads f)
    (m : Nat) : (skip m M).Reads (fun k => f (k.add m)) := fun k =>
  (readout_skip M (fun e => Option.some_ne_none _ ((h m).symm.trans e)) k).trans (h (k.add m))

/-! ### Two machines -/

/-- `op` of the two entries, or `none` if one of them is missing. -/
def both {A : Type u} {B : Type v} {C : Type w} (op : A → B → C) (x : Option A) (y : Option B) :
    Option C :=
  Option.rec (motive := fun _ => Option C) Option.none (fun a => Option.map (op a) y) x

/-- The pair machine: its state is a pair of states, it emits `op` of the two items, and it moves
in both components as long as both move. -/
def pair {O : Type u} {P : Type v} {Q : Type w} {S : Type x} {T : Type y} (op : O → P → Q)
    (M : Machine O S) (N : Machine P T) : Machine Q (Prod S T) :=
  ⟨Prod.mk M.start N.start, fun p => Prod.mk (op (M.output p.fst) (N.output p.snd))
    (both Prod.mk (M.next p.fst) (N.next p.snd))⟩

/-- **The pair machine computes index by index.** Its item at `k` is `op` of the two items at `k`,
and it has stopped as soon as one of the two machines has. -/
theorem readout_pair {O : Type u} {P : Type v} {Q : Type w} {S : Type x} {T : Type y}
    (op : O → P → Q) (M : Machine O S) (N : Machine P T) (k : Nat) :
    Eq ((pair op M N).readout k) (both op (M.readout k) (N.readout k)) :=
  let W := pair op M N
  have cases : ∀ {C : Option S → Option T → Prop}, C Option.none Option.none →
      (∀ t, C Option.none (Option.some t)) → (∀ s, C (Option.some s) Option.none) →
      (∀ s t, C (Option.some s) (Option.some t)) → ∀ a b, C a b := fun {C} nn ns sn ss a b =>
    Option.rec (motive := fun a => C a b) (Option.rec (motive := C Option.none) nn ns b)
      (fun s => Option.rec (motive := C (Option.some s)) (sn s) (ss s) b) a
  have move : ∀ a b, Eq (W.advance (both Prod.mk a b)) (both Prod.mk (M.advance a) (N.advance b)) :=
    cases rfl (fun _ => rfl)
      (fun s => Option.rec (motive := fun x => Eq (Option.none : Option (Prod S T))
        (both Prod.mk x Option.none)) rfl (fun _ => rfl) (M.next s)) (fun _ _ => rfl)
  have states : Eq (W.state k) (both Prod.mk (M.state k) (N.state k)) :=
    Nat.rec (motive := fun k => Eq (W.state k) (both Prod.mk (M.state k) (N.state k))) rfl
      (fun k ih => (congrArg W.advance ih).trans (move (M.state k) (N.state k))) k
  (congrArg (Option.map W.output) states).trans
    (cases (C := fun a b => Eq (Option.map W.output (both Prod.mk a b))
      (both op (Option.map M.output a) (Option.map N.output b))) rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (M.state k) (N.state k))

/-- Two machines that read out `f` and `g` have a pair machine that reads out `op (f k) (g k)`. -/
theorem reads_pair {O : Type u} {P : Type v} {Q : Type w} {S : Type x} {T : Type y}
    (op : O → P → Q) {M : Machine O S} {N : Machine P T} {f : Nat → O} {g : Nat → P}
    (hf : M.Reads f) (hg : N.Reads g) : (pair op M N).Reads (fun k => op (f k) (g k)) := fun k =>
  (readout_pair op M N k).trans ((congrArg (fun x => both op x (N.readout k)) (hf k)).trans
    (congrArg (Option.map (op (f k))) (hg k)))

/-- The pair machine never stops exactly when neither machine stops. -/
theorem productive_pair_iff {O : Type u} {P : Type v} {Q : Type w} {S : Type x} {T : Type y}
    (op : O → P → Q) (M : Machine O S) (N : Machine P T) :
    Iff (pair op M N).Productive (And M.Productive N.Productive) :=
  Iff.intro
    (fun h => And.intro
      (fun k e => h k ((readout_pair op M N k).trans
        (congrArg (fun x => both op x (N.readout k)) e)))
      (fun k e => h k ((readout_pair op M N k).trans
        ((congrArg (both op (M.readout k)) e).trans
          (Option.rec (motive := fun x => Eq (both op x Option.none) Option.none) rfl
            (fun _ => rfl) (M.readout k))))))
    (fun h => (productive_iff_reads _).mpr (Exists.intro _
      (reads_pair op (M.reads_stream h.left) (N.reads_stream h.right))))

/-! ### Reading at chosen indices -/

/-- The machine that emits the items of `M` at the indices `f 0, f 1, …`. Its state is a state of
`M` and a counter, and in one step it runs `M` for `f (k + 1) - f k` steps. -/
def resample {O : Type u} {S : Type v} (f : Nat → Nat) (M : Machine O S) :
    Machine O (Prod S Nat) :=
  ⟨Prod.mk (skip (f Nat.zero) M).start Nat.zero, fun p => Prod.mk (M.output p.fst)
    (Option.map (fun t => Prod.mk t p.snd.succ)
      ((M.startAt p.fst).state ((f p.snd.succ).sub (f p.snd))))⟩

/-- **Reading at chosen indices.** Let `f` never decrease and let the machine have an item at
`f 0`. Then `resample f M` has at `k` the item of `M` at `f k`, or none if there is no such
item. -/
theorem readout_resample {O : Type u} {S : Type v} {f : Nat → Nat} (hf : Arithmetic.Monotone f)
    (M : Machine O S) (h : Not (Eq (M.readout (f Nat.zero)) Option.none)) (k : Nat) :
    Eq ((resample f M).readout k) (M.readout (f k)) :=
  let W := resample f M
  have states : Eq (W.state k) (Option.map (fun s => Prod.mk s k) (M.state (f k))) :=
    Nat.rec (motive := fun k =>
        Eq (W.state k) (Option.map (fun s => Prod.mk s k) (M.state (f k))))
      ((Option.eq_none_or_eq_some (M.state (f Nat.zero))).elim
        (fun e => False.elim (h ((M.readout_eq_none_iff _).mpr e)))
        (fun e => e.elim (fun _ hs =>
          (congrArg (fun x : Option S => Option.some (Prod.mk (x.getD M.start) Nat.zero)) hs).trans
            (congrArg (Option.map (fun s => Prod.mk s Nat.zero)) hs).symm)))
      (fun k ih => (congrArg W.advance ih).trans ((Option.eq_none_or_eq_some (M.state (f k))).elim
        (fun e =>
          have later : Eq (M.state (f k.succ)) Option.none := (M.readout_eq_none_iff _).mp
            (M.readout_none_of_le (hf k k.succ (Nat.le_succ k)) ((M.readout_eq_none_iff _).mpr e))
          (congrArg (fun x => W.advance (Option.map (fun s => Prod.mk s k) x)) e).trans
            (congrArg (Option.map (fun s => Prod.mk s k.succ)) later).symm)
        (fun e => e.elim (fun _ hs =>
          (congrArg (fun x => W.advance (Option.map (fun s => Prod.mk s k) x)) hs).trans
            (congrArg (Option.map (fun s => Prod.mk s k.succ))
              ((M.state_startAt hs ((f k.succ).sub (f k))).trans
                (congrArg M.state (Nat.add_sub_of_le (hf k k.succ (Nat.le_succ k)))))))))) k
  (congrArg (Option.map W.output) states).trans
    (Option.rec (motive := fun x => Eq (Option.map W.output (Option.map (fun s => Prod.mk s k) x))
      (Option.map M.output x)) rfl (fun _ => rfl) (M.state (f k)))

/-- A machine that reads out `g` reads out `g (f k)` when it is read at indices `f k` that never
decrease. -/
theorem reads_resample {O : Type u} {S : Type v} {f : Nat → Nat} (hf : Arithmetic.Monotone f)
    {M : Machine O S} {g : Nat → O} (h : M.Reads g) :
    (resample f M).Reads (fun k => g (f k)) := fun k =>
  (readout_resample hf M (fun e => Option.some_ne_none _ ((h (f Nat.zero)).symm.trans e)) k).trans
    (h (f k))

end Omega.Machine

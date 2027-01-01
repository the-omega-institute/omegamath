/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.Machine.Operations
public import OmegaMath.Computability.Recursive.Arithmetic

/-!
Omega original.

Machines whose states have codes on which one step is computed by a function of a given class, for
example a primitive recursive or a total recursive one. Operations on the items, pairs, later
starts and reading at computable indices keep this property. A sequence is the readout of such a
machine exactly when it is a computable function of the index, whatever the states and their codes
are.
-/

noncomputable section

@[expose] public section

namespace Omega.Machine

open Omega Omega.Computability
open Coding (nat)

/-- The machine is effective for the class `C` and the coding `o` of the items: its states have a
coding for which the step, as a function from states to an item and possibly a next state, is
computable in `C`. -/
def Effective (C : (Nat → Nat) → Prop) {O : Type u} {S : Type v} (o : Coding O)
    (M : Machine O S) : Prop :=
  Exists (fun c : Coding S => Computable C c (o.prod c.option) M.step)

/-- A machine that is effective for a class is effective for every larger class. -/
theorem Effective.mono {C D : (Nat → Nat) → Prop} {O : Type u} {S : Type v} {o : Coding O}
    {M : Machine O S} (sub : ∀ g, C g → D g) (h : M.Effective C o) : M.Effective D o :=
  h.elim (fun c hc => Exists.intro c (hc.mono sub))

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type t} {O : Type u} {P : Type u'} {Q : Type u''} {S : Type v} {T : Type w}
variable {x : Coding X} {o : Coding O} {p : Coding P} {q : Coding Q}
include h

/-! ### The parts of a step -/

/-- The item emitted in a state is computable. -/
theorem computable_output {c : Coding S} {M : Machine O S}
    (hM : Computable C c (o.prod c.option) M.step) : Computable C c o M.output := h.fst hM

/-- The next state of a state is computable. -/
theorem computable_next {c : Coding S} {M : Machine O S}
    (hM : Computable C c (o.prod c.option) M.step) : Computable C c c.option M.next := h.snd hM

/-- The state reached after a computable number of steps from a computable state is computable. -/
theorem computable_orbit {c : Coding S} {M : Machine O S}
    (hM : Computable C c (o.prod c.option) M.step) {s : X → Option S} {n : X → Nat}
    (hs : Computable C x c.option s) (hn : Computable C x nat n) :
    Computable C x c.option (fun a => FiniteOrbit.orbit M.advance (s a) (n a)) :=
  have i := h.identity (x.prod (nat.prod c.option))
  have step : Computable C (x.prod (nat.prod c.option)) c.option
      (fun r => M.advance r.snd.snd) :=
    h.optionCases (h.constant _ c.option Option.none)
      (h.compose (computable_next h hM) (h.snd (h.identity _))) (h.snd (h.snd i))
  h.natRec hs step hn

/-- The items at computable indices are computable. -/
theorem computable_readout {c : Coding S} {M : Machine O S}
    (hM : Computable C c (o.prod c.option) M.step) {n : X → Nat} (hn : Computable C x nat n) :
    Computable C x o.option (fun a => M.readout (n a)) :=
  h.optionMap (h.compose (computable_output h hM) (h.snd (h.identity _)))
    (computable_orbit h hM (h.constant x c.option (Option.some M.start)) hn)

/-! ### Operations on machines -/

omit h in
/-- **Any start.** Effectiveness does not depend on the start. -/
theorem effective_startAt {M : Machine O S} (hM : M.Effective C o) (s : S) :
    (M.startAt s).Effective C o := hM

omit h in
/-- **A later start.** A machine started some steps later stays effective. -/
theorem effective_skip {M : Machine O S} (hM : M.Effective C o) (m : Nat) :
    (skip m M).Effective C o := hM

/-- **Change of the items.** A computable operation on the items keeps a machine effective. -/
theorem effective_post {g : O → Q} (hg : Computable C o q g) {M : Machine O S}
    (hM : M.Effective C o) : (post g M).Effective C q :=
  hM.elim (fun c hc => Exists.intro c
    (h.prodMk (h.compose hg (computable_output h hc)) (computable_next h hc)))

/-- **Pairs.** The pair of two effective machines with a computable operation on the two items is
effective. -/
theorem effective_pair {op : O → P → Q}
    (ho : Computable C (o.prod p) q (fun r => op r.fst r.snd)) {M : Machine O S} {N : Machine P T}
    (hM : M.Effective C o) (hN : N.Effective C p) : (pair op M N).Effective C q :=
  hM.elim (fun c hc => hN.elim (fun d hd =>
    have i := h.identity (c.prod d)
    have item := h.apply₂ ho (h.compose (computable_output h hc) (h.fst i))
      (h.compose (computable_output h hd) (h.snd i))
    have m := h.compose (computable_next h hc) (h.fst i)
    have n := h.compose (computable_next h hd) (h.snd i)
    have j := h.identity ((c.prod d).prod c)
    have k := h.identity (((c.prod d).prod c).prod d)
    have both_next := h.prodMk (h.snd (h.fst k)) (h.snd k)
    have move : Computable C (c.prod d) (c.prod d).option
        (fun r => both Prod.mk (M.next r.fst) (N.next r.snd)) :=
      h.optionCases
        (s := fun r => Option.map (Prod.mk r.snd) (N.next r.fst.snd))
        (h.constant _ _ Option.none)
        (h.optionMap (g := fun r => Prod.mk r.fst.snd r.snd) both_next (h.compose n (h.fst j))) m
    Exists.intro (c.prod d) (h.prodMk item move)))

/-- **Reading at chosen indices.** An effective machine read at the indices `f 0, f 1, …` is
effective if `f` belongs to the class. The indices may also decrease; the readout is the expected
one when they never do. -/
theorem effective_resample {f : Nat → Nat} (hf : C f) {M : Machine O S} (hM : M.Effective C o) :
    (resample f M).Effective C o :=
  hM.elim (fun c hc =>
    have i := h.identity (c.prod nat)
    have k := h.snd i
    have steps := h.natSub (h.apply hf (h.natSucc k)) (h.apply hf k)
    have state := computable_orbit h hc (h.some (h.fst i)) steps
    have j := h.identity ((c.prod nat).prod c)
    have next := h.prodMk (h.snd j) (h.natSucc (h.snd (h.fst j)))
    Exists.intro (c.prod nat) (h.prodMk (h.compose (computable_output h hc) (h.fst i))
      (h.optionMap (g := fun r => Prod.mk r.snd r.fst.snd.succ) next state)))

/-! ### Machines and computable sequences -/

/-- **The readout is computable.** The items of an effective machine, which may be missing after it
stops, are a computable function of the index. -/
theorem computable_of_effective {M : Machine O S} (hM : M.Effective C o) :
    Computable C nat o.option M.readout :=
  hM.elim (fun _ hc => computable_readout h hc (h.identity nat))

/-- A sequence that is read out by an effective machine is computable. -/
theorem computable_of_reads {M : Machine O S} (hM : M.Effective C o) {f : Nat → O}
    (hf : M.Reads f) : Computable C nat o f :=
  (h.optionGetD (computable_of_effective h hM) (h.constant nat o (f Nat.zero))).congr
    (fun k => congrArg (fun y : Option O => y.getD (f Nat.zero)) (hf k))

/-- The counting machine of a sequence is effective exactly when the sequence is computable. -/
theorem effective_ofStream_iff (f : Nat → O) :
    Iff ((ofStream f).Effective C o) (Computable C nat o f) :=
  Iff.intro (fun hM => computable_of_reads h hM (reads_ofStream f))
    (fun hf => Exists.intro nat
      (h.prodMk hf (h.some (h.natSucc (h.identity nat)))))

/-- **Effective machines and computable sequences.** A sequence is the readout of an effective
machine exactly when it is a computable function of the index. -/
theorem exists_effective_reads_iff (f : Nat → O) :
    Iff (Exists (fun S : Type => Exists (fun M : Machine O S =>
      And (M.Effective C o) (M.Reads f)))) (Computable C nat o f) :=
  Iff.intro (fun hS => hS.elim (fun _ hM => hM.elim (fun _ hf =>
      computable_of_reads h hf.left hf.right)))
    (fun hf => Exists.intro Nat (Exists.intro (ofStream f)
      (And.intro ((effective_ofStream_iff h f).mpr hf) (reads_ofStream f))))

/-- **Effective machines that may stop.** A sequence of possibly missing items is the readout of an
effective machine exactly when it is computable, its first item is present and no item follows a
missing one. -/
theorem exists_effective_readout_iff (r : Nat → Option O) :
    Iff (Exists (fun S : Type => Exists (fun M : Machine O S =>
        And (M.Effective C o) (∀ k, Eq (M.readout k) (r k)))))
      (And (Computable C nat o.option r) (And (Not (Eq (r Nat.zero) Option.none))
        (∀ k, Eq (r k) Option.none → Eq (r k.succ) Option.none))) :=
  Iff.intro
    (fun hS => hS.elim (fun _ hM => hM.elim (fun M hr => And.intro
      ((computable_of_effective h hr.left).congr hr.right)
      (And.intro (fun e => Option.some_ne_none _ ((hr.right Nat.zero).trans e))
        (fun k e => (hr.right k.succ).symm.trans
          (M.readout_none_of_le (Nat.le_succ k) ((hr.right k).trans e)))))))
    (fun hr => (Option.eq_none_or_eq_some (r Nat.zero)).elim
      (fun e => False.elim (hr.right.left e))
      (fun first => first.elim (fun a ha =>
        let M : Machine O Nat := ⟨Nat.zero, fun k => Prod.mk ((r k).getD a)
          (Option.map (fun _ => k.succ) (r k.succ))⟩
        have i := h.identity nat
        have step : Computable C nat (o.prod nat.option) M.step :=
          h.prodMk (h.optionGetD hr.left (h.constant nat o a))
            (h.optionMap (g := fun p => p.fst.succ)
              (h.natSucc (h.fst (h.identity (nat.prod o))))
              (h.compose hr.left (h.natSucc i)))
        have states : ∀ k, Eq (M.state k) (Option.map (fun _ => k) (r k)) := fun k =>
          Nat.rec (motive := fun k => Eq (M.state k) (Option.map (fun _ => k) (r k)))
            (congrArg (Option.map (fun _ => Nat.zero)) ha).symm
            (fun k ih => (congrArg M.advance ih).trans ((Option.eq_none_or_eq_some (r k)).elim
              (fun e => (congrArg (fun y => M.advance (Option.map (fun _ => k) y)) e).trans
                (congrArg (Option.map (fun _ => k.succ)) (hr.right.right k e)).symm)
              (fun e => e.elim (fun _ hb =>
                congrArg (fun y => M.advance (Option.map (fun _ => k) y)) hb)))) k
        Exists.intro Nat (Exists.intro M (And.intro (Exists.intro nat step)
          (fun k => (congrArg (Option.map M.output) (states k)).trans
            (Option.rec (motive := fun y => Eq (r k) y →
                Eq (Option.map M.output (Option.map (fun _ => k) y)) y)
              (fun _ => rfl)
              (fun _ e => congrArg (fun y : Option O => Option.some (y.getD a)) e)
              (r k) rfl)))))))

end

end Omega.Machine

/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.Machine.Operations

/-!
Omega original.

Comparison of machines by their items at every index. Two machines agree exactly when some
relation between their states is kept by both steps. A map of states that commutes with the steps
keeps the readout, and the readout is the only way to send states to sequences that respects the
steps. The operations on machines keep agreement, also for machines that stop.
-/

noncomputable section

@[expose] public section

namespace Omega.Machine

open Omega

/-! ### Agreement at every index -/

/-- Both options are `none`, or both have entries and these are related by `E`. -/
def Matches {A : Type u} {B : Type v} (E : A → B → Prop) (x : Option A) (y : Option B) : Prop :=
  Option.rec (motive := fun _ => Prop)
    (Option.rec (motive := fun _ => Prop) True (fun _ => False) y)
    (fun a => Option.rec (motive := fun _ => Prop) False (fun b => E a b) y) x

/-- Two options match for equality exactly when they are equal. -/
theorem matches_eq_iff {A : Type u} (x y : Option A) :
    Iff (Matches (fun a b => Eq a b) x y) (Eq x y) :=
  Iff.intro
    (Option.rec (motive := fun x => Matches (fun a b => Eq a b) x y → Eq x y)
      (Option.rec (motive := fun y => Matches (fun a b : A => Eq a b) Option.none y →
        Eq Option.none y) (fun _ => rfl) (fun _ h => False.elim h) y)
      (fun a => Option.rec (motive := fun y => Matches (fun a b => Eq a b) (Option.some a) y →
        Eq (Option.some a) y) (fun h => False.elim h) (fun _ h => congrArg Option.some h) y) x)
    (fun h => Eq.subst (motive := Matches (fun a b => Eq a b) x) h
      (Option.rec (motive := fun x => Matches (fun a b => Eq a b) x x) True.intro
        (fun _ => rfl) x))

/-- At every index the two machines have both stopped, or they emit items related by `E`. The two
machines may have different states and different items. -/
def Agree {O : Type u} {P : Type v} {S : Type w} {T : Type z} (E : O → P → Prop)
    (M : Machine O S) (N : Machine P T) : Prop :=
  ∀ k, Matches E (M.readout k) (N.readout k)

/-- Matching is preserved when both entries are mapped, for relations that correspond under the two
maps. -/
theorem matches_map_iff {A : Type u} {B : Type v} {C : Type w} {D : Type z} {E : A → B → Prop}
    {F : C → D → Prop} {f : A → C} {g : B → D} (h : ∀ a b, Iff (F (f a) (g b)) (E a b))
    (x : Option A) (y : Option B) :
    Iff (Matches F (Option.map f x) (Option.map g y)) (Matches E x y) :=
  Option.rec (motive := fun x => Iff (Matches F (Option.map f x) (Option.map g y)) (Matches E x y))
    (Option.rec (motive := fun y => Iff (Matches F Option.none (Option.map g y))
      (Matches E Option.none y)) Iff.rfl (fun _ => Iff.rfl) y)
    (fun a => Option.rec (motive := fun y => Iff (Matches F (Option.some (f a)) (Option.map g y))
      (Matches E (Option.some a) y)) Iff.rfl (h a) y) x

/-- If `E` implies the reversed relation `F`, agreement for `E` implies the reversed agreement for
`F`. For a symmetric relation on items agreement is symmetric. -/
theorem agree_symm {O : Type u} {P : Type v} {S : Type w} {T : Type z} {E : O → P → Prop}
    {F : P → O → Prop} (e : ∀ a b, E a b → F b a) {M : Machine O S} {N : Machine P T}
    (h : Agree E M N) : Agree F N M := fun k =>
  Option.rec (motive := fun x => Matches E x (N.readout k) → Matches F (N.readout k) x)
    (Option.rec (motive := fun y => Matches E Option.none y → Matches F y Option.none)
      (fun m => m) (fun _ m => m) (N.readout k))
    (fun a => Option.rec (motive := fun y => Matches E (Option.some a) y →
      Matches F y (Option.some a)) (fun m => m) (e a) (N.readout k)) (M.readout k) (h k)

/-- `R` relates the start states, and related states emit items related by `E` and then both stop
or both move to related states. -/
def Simulation {O : Type u} {P : Type v} {S : Type w} {T : Type z} (E : O → P → Prop)
    (M : Machine O S) (N : Machine P T) (R : S → T → Prop) : Prop :=
  And (R M.start N.start)
    (∀ s t, R s t → And (E (M.output s) (N.output t)) (Matches R (M.next s) (N.next t)))

private theorem matches_mono {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    {R : A → B → Prop} {E : C → D → Prop} {f : A → Option C} {g : B → Option D}
    (h : ∀ a b, R a b → Matches E (f a) (g b)) (x : Option A) (y : Option B)
    (m : Matches R x y) : Matches E
      (Option.rec (motive := fun _ => Option C) Option.none f x)
      (Option.rec (motive := fun _ => Option D) Option.none g y) :=
  Option.rec (motive := fun x => Matches R x y → Matches E
      (Option.rec (motive := fun _ => Option C) Option.none f x)
      (Option.rec (motive := fun _ => Option D) Option.none g y))
    (Option.rec (motive := fun y => Matches R Option.none y → Matches E Option.none
        (Option.rec (motive := fun _ => Option D) Option.none g y))
      (fun _ => True.intro) (fun _ m => False.elim m) y)
    (fun a => Option.rec (motive := fun y => Matches R (Option.some a) y → Matches E (f a)
        (Option.rec (motive := fun _ => Option D) Option.none g y))
      (fun m => False.elim m) (fun b m => h a b m) y) x m

private theorem map_eq_rec {A : Type u} {B : Type v} (f : A → B) (x : Option A) :
    Eq (Option.map f x) (Option.rec (motive := fun _ => Option B) Option.none
      (fun a => Option.some (f a)) x) :=
  Option.rec (motive := fun x => Eq (Option.map f x)
    (Option.rec (motive := fun _ => Option B) Option.none (fun a => Option.some (f a)) x))
    rfl (fun _ => rfl) x

/-- A relation that is kept by both steps relates the items at every index. -/
theorem agree_of_simulation {O : Type u} {P : Type v} {S : Type w} {T : Type z}
    {E : O → P → Prop} {M : Machine O S} {N : Machine P T} {R : S → T → Prop}
    (h : Simulation E M N R) : Agree E M N := fun k =>
  have states : Matches R (M.state k) (N.state k) :=
    Nat.rec (motive := fun k => Matches R (M.state k) (N.state k)) h.left
      (fun _ ih => matches_mono (fun s t r => (h.right s t r).right) _ _ ih) k
  Eq.subst (motive := fun x => Matches E x (N.readout k)) (map_eq_rec M.output (M.state k)).symm
    (Eq.subst (motive := fun y => Matches E _ y) (map_eq_rec N.output (N.state k)).symm
      (matches_mono (E := E) (f := fun s => Option.some (M.output s))
        (g := fun t => Option.some (N.output t)) (fun s t r => (h.right s t r).left) _ _ states))

/-- **Agreement is the existence of a simulation.** Two machines emit related items at every index
exactly when some relation between their states contains the two start states and is kept by both
steps. For equality of items this is equality of the two readouts. -/
theorem agree_iff_simulation {O : Type u} {P : Type v} {S : Type w} {T : Type z}
    {E : O → P → Prop} {M : Machine O S} {N : Machine P T} :
    Iff (Agree E M N) (Exists (fun R => Simulation E M N R)) :=
  Iff.intro
    (fun h => Exists.intro (fun s t => Agree E (M.startAt s) (N.startAt t)) (And.intro h
      (fun s t r => And.intro (r Nat.zero)
        (have later : ∀ k, Matches E
            (Option.rec (motive := fun _ => Option O) Option.none
              (fun s => (M.startAt s).readout k) (M.next s))
            (Option.rec (motive := fun _ => Option P) Option.none
              (fun t => (N.startAt t).readout k) (N.next t)) := fun k =>
          Eq.subst (motive := fun x => Matches E x _) (M.readout_startAt_succ s k)
            (Eq.subst (motive := fun y => Matches E ((M.startAt s).readout k.succ) y)
              (N.readout_startAt_succ t k) (r k.succ))
        Option.rec (motive := fun x => (∀ k, Matches E
              (Option.rec (motive := fun _ => Option O) Option.none
                (fun s => (M.startAt s).readout k) x)
              (Option.rec (motive := fun _ => Option P) Option.none
                (fun t => (N.startAt t).readout k) (N.next t))) →
            Matches (fun s t => Agree E (M.startAt s) (N.startAt t)) x (N.next t))
          (Option.rec (motive := fun y => (∀ k, Matches E Option.none
                (Option.rec (motive := fun _ => Option P) Option.none
                  (fun t => (N.startAt t).readout k) y)) →
              Matches (fun s t => Agree E (M.startAt s) (N.startAt t)) Option.none y)
            (fun _ => True.intro) (fun _ m => False.elim (m Nat.zero)) (N.next t))
          (fun s => Option.rec (motive := fun y => (∀ k, Matches E ((M.startAt s).readout k)
                (Option.rec (motive := fun _ => Option P) Option.none
                  (fun t => (N.startAt t).readout k) y)) →
              Matches (fun s t => Agree E (M.startAt s) (N.startAt t)) (Option.some s) y)
            (fun m => False.elim (m Nat.zero)) (fun _ m => m) (N.next t))
          (M.next s) later))))
    (fun h => h.elim (fun _ hR => agree_of_simulation hR))

/-- Machines that emit equal items at every index have equal readouts, and conversely. -/
theorem agree_eq_iff {O : Type u} {S : Type v} {T : Type w} {M : Machine O S} {N : Machine O T} :
    Iff (Agree (fun a b => Eq a b) M N) (∀ k, Eq (M.readout k) (N.readout k)) :=
  Iff.intro (fun h k => (matches_eq_iff _ _).mp (h k)) (fun h k => (matches_eq_iff _ _).mpr (h k))

/-- For machines that never stop, agreement is the relation `E` between the items at every
index. -/
theorem agree_iff_of_reads {O : Type u} {P : Type v} {S : Type w} {T : Type z}
    {E : O → P → Prop} {M : Machine O S} {N : Machine P T} {f : Nat → O} {g : Nat → P}
    (hf : M.Reads f) (hg : N.Reads g) : Iff (Agree E M N) (∀ k, E (f k) (g k)) :=
  Iff.intro
    (fun h k => Eq.subst (motive := fun x => Matches E x (Option.some (g k))) (hf k)
      (Eq.subst (motive := Matches E (M.readout k)) (hg k) (h k)))
    (fun h k => Eq.subst (motive := fun x => Matches E x (N.readout k)) (hf k).symm
      (Eq.subst (motive := Matches E (Option.some (f k))) (hg k).symm (h k)))

/-! ### Maps that commute with the steps -/

/-- The state is reached from the start after finitely many steps. -/
def Reached {O : Type u} {S : Type v} (M : Machine O S) (s : S) : Prop :=
  Exists (fun k => Eq (M.state k) (Option.some s))

/-- **Maps of machines keep the readout.** Let `h` send the start to the start and commute with
the steps in every state reached from the start: `h s` emits the item of `s`, and stops or moves to
the image of the next state. Then both machines have the same item at every index. -/
theorem readout_eq_of_map {O : Type u} {S : Type v} {T : Type w} {M : Machine O S}
    {N : Machine O T} (h : S → T) (start : Eq (h M.start) N.start)
    (commutes : ∀ s, M.Reached s →
      Eq (N.step (h s)) (Prod.mk (M.output s) (Option.map h (M.next s)))) (k : Nat) :
    Eq (M.readout k) (N.readout k) :=
  agree_eq_iff.mp (agree_of_simulation (R := fun s t => And (M.Reached s) (Eq (h s) t))
    (And.intro (And.intro (Exists.intro Nat.zero rfl) start) (fun s t r =>
      have moved : Eq (N.step t) (Prod.mk (M.output s) (Option.map h (M.next s))) :=
        (congrArg N.step r.right).symm.trans (commutes s r.left)
      And.intro (congrArg Prod.fst moved).symm
        (Eq.subst (motive := Matches (fun s t => And (M.Reached s) (Eq (h s) t)) (M.next s))
          (congrArg Prod.snd moved).symm
          (have closed : ∀ u, Eq (M.next s) (Option.some u) → M.Reached u := fun _ e =>
            r.left.elim (fun k hk => Exists.intro k.succ ((congrArg M.advance hk).trans e))
          Option.rec (motive := fun x => (∀ u, Eq x (Option.some u) → M.Reached u) →
              Matches (fun s t => And (M.Reached s) (Eq (h s) t)) x (Option.map h x))
            (fun _ => True.intro) (fun u c => And.intro (c u rfl) rfl) (M.next s) closed)))))
    k

/-- `φ` sends each state to a sequence of possibly missing items and respects the step: the first
item is the item of the state, and the rest is the sequence of the next state, or nothing if the
machine stops. -/
def Unfolds {O : Type u} {S : Type v} (M : Machine O S) (φ : S → Nat → Option O) : Prop :=
  ∀ s, And (Eq (φ s Nat.zero) (Option.some (M.output s)))
    (∀ k, Eq (φ s k.succ) (Option.rec (motive := fun _ => Option O) Option.none
      (fun t => φ t k) (M.next s)))

/-- **The readout is the only unfolding.** A map from the states to sequences respects the step
exactly when it sends every state to the readout of the machine started there. In particular two
such maps agree at every state and every index. -/
theorem unfolds_iff {O : Type u} {S : Type v} (M : Machine O S) (φ : S → Nat → Option O) :
    Iff (M.Unfolds φ) (∀ s k, Eq (φ s k) ((M.startAt s).readout k)) :=
  Iff.intro
    (fun h s k => Nat.rec (motive := fun k => ∀ s, Eq (φ s k) ((M.startAt s).readout k))
      (fun s => (h s).left)
      (fun k ih s => ((h s).right k).trans ((Option.rec (motive := fun x =>
          Eq (Option.rec (motive := fun _ => Option O) Option.none (fun t => φ t k) x)
            (Option.rec (motive := fun _ => Option O) Option.none
              (fun t => (M.startAt t).readout k) x)) rfl (fun t => ih t) (M.next s)).trans
        (M.readout_startAt_succ s k).symm)) k s)
    (fun h s => And.intro (h s Nat.zero) (fun k => (h s k.succ).trans
      ((M.readout_startAt_succ s k).trans (Option.rec (motive := fun x =>
          Eq (Option.rec (motive := fun _ => Option O) Option.none
              (fun t => (M.startAt t).readout k) x)
            (Option.rec (motive := fun _ => Option O) Option.none (fun t => φ t k) x))
        rfl (fun t => (h t k).symm) (M.next s)))))

/-- `φ` sends each state to an infinite sequence that starts with the item of the state and, if the
machine moves on, continues with the sequence of the next state. -/
def UnfoldsForever {O : Type u} {S : Type v} (M : Machine O S) (φ : S → Nat → O) : Prop :=
  ∀ s, And (Eq (φ s Nat.zero) (M.output s))
    (∀ t, Eq (M.next s) (Option.some t) → ∀ k, Eq (φ s k.succ) (φ t k))

/-- **Maps to infinite sequences.** A map from the states to infinite sequences that respects the
step has, for every state, the items of the machine started there, at every index the machine
reaches. -/
theorem readout_of_unfoldsForever {O : Type u} {S : Type v} {M : Machine O S} {φ : S → Nat → O}
    (h : M.UnfoldsForever φ) (k : Nat) : ∀ s o,
      Eq ((M.startAt s).readout k) (Option.some o) → Eq (φ s k) o :=
  Nat.rec (motive := fun k => ∀ s o, Eq ((M.startAt s).readout k) (Option.some o) → Eq (φ s k) o)
    (fun s _ e => (h s).left.trans (Option.some.inj e))
    (fun k ih s o e =>
      Option.rec (motive := fun x => Eq (M.next s) x → Eq (Option.rec
          (motive := fun _ => Option O) Option.none (fun t => (M.startAt t).readout k) x)
          (Option.some o) → Eq (φ s k.succ) o)
        (fun _ e => False.elim (Option.some_ne_none _ e.symm))
        (fun t next e => ((h s).right t next k).trans (ih t o e)) (M.next s) rfl
        ((M.readout_startAt_succ s k).symm.trans e)) k

/-- Two maps from the states to infinite sequences that respect the step agree at every index, for
every state from which the machine never stops. -/
theorem unfoldsForever_unique {O : Type u} {S : Type v} {M : Machine O S} {φ ψ : S → Nat → O}
    (h : M.UnfoldsForever φ) (g : M.UnfoldsForever ψ) {s : S} (p : (M.startAt s).Productive)
    (k : Nat) : Eq (φ s k) (ψ s k) :=
  have e := reads_stream (M.startAt s) p k
  (readout_of_unfoldsForever h k s _ e).trans (readout_of_unfoldsForever g k s _ e).symm

/-! ### Operations keep agreement -/

/-- Applying `f` and `g` to the items turns agreement for `E` into agreement for `F`, and back, if
`F (f a) (g b)` is equivalent to `E a b`. -/
theorem agree_post_iff {O : Type u} {P : Type v} {O' : Type u'} {P' : Type v'} {S : Type w}
    {T : Type z} {E : O → P → Prop} {F : O' → P' → Prop} {f : O → O'} {g : P → P'}
    (e : ∀ a b, Iff (F (f a) (g b)) (E a b)) {M : Machine O S} {N : Machine P T} :
    Iff (Agree F (post f M) (post g N)) (Agree E M N) :=
  have step := fun k =>
    Eq.subst (motive := fun x => Iff (Matches F x ((post g N).readout k))
        (Matches E (M.readout k) (N.readout k))) (readout_post f M k).symm
      (Eq.subst (motive := fun y => Iff (Matches F (Option.map f (M.readout k)) y)
          (Matches E (M.readout k) (N.readout k))) (readout_post g N k).symm
        (matches_map_iff e _ _))
  Iff.intro (fun h k => (step k).mp (h k)) (fun h k => (step k).mpr (h k))

private theorem readout_skip_stopped {O : Type u} {S : Type v} (M : Machine O S) {m : Nat}
    (e : Eq (M.readout m) Option.none) (k : Nat) :
    Eq ((skip m M).readout k) (M.readout k) :=
  congrArg (fun x : Option S => (M.startAt (x.getD M.start)).readout k)
    ((M.readout_eq_none_iff m).mp e)

/-- Machines that agree still agree after both start `m` steps later. They have stopped before `m`
together or not at all, so either both starts move or both stay. -/
theorem agree_skip {O : Type u} {P : Type v} {S : Type w} {T : Type z} {E : O → P → Prop}
    {M : Machine O S} {N : Machine P T} (h : Agree E M N) (m : Nat) :
    Agree E (skip m M) (skip m N) :=
  have transport : ∀ {x x' : Option O} {y y' : Option P}, Eq x' x → Eq y' y →
      Matches E x y → Matches E x' y' := fun {x _ _ y'} ex ey r =>
    Eq.subst (motive := fun x => Matches E x y') ex.symm
      (Eq.subst (motive := Matches E x) ey.symm r)
  (Option.eq_none_or_eq_some (M.readout m)).elim
    (fun e => (Option.eq_none_or_eq_some (N.readout m)).elim
      (fun e' k => transport (readout_skip_stopped M e k) (readout_skip_stopped N e' k) (h k))
      (fun e' => e'.elim (fun _ hb => False.elim (transport e.symm hb.symm (h m)))))
    (fun e => e.elim (fun _ ha => (Option.eq_none_or_eq_some (N.readout m)).elim
      (fun e' => False.elim (transport ha.symm e'.symm (h m)))
      (fun e' => e'.elim (fun _ hb k => transport
        (readout_skip M (fun z => Option.some_ne_none _ (ha.symm.trans z)) k)
        (readout_skip N (fun z => Option.some_ne_none _ (hb.symm.trans z)) k) (h (k.add m))))))

private theorem matches_both {A : Type u} {A' : Type u'} {B : Type v} {B' : Type v'} {C : Type w}
    {C' : Type w'} {E : A → A' → Prop} {F : B → B' → Prop} {G : C → C' → Prop} {op : A → B → C}
    {op' : A' → B' → C'} (e : ∀ a a' b b', E a a' → F b b' → G (op a b) (op' a' b'))
    (x : Option A) (x' : Option A') (y : Option B) (y' : Option B') (h : Matches E x x')
    (g : Matches F y y') : Matches G (both op x y) (both op' x' y') :=
  matches_mono (R := E) (E := G) (f := fun a => Option.map (op a) y)
    (g := fun a => Option.map (op' a) y') (fun a a' r =>
      Eq.subst (motive := fun z => Matches G z (Option.map (op' a') y')) (map_eq_rec (op a) y).symm
        (Eq.subst (motive := Matches G _) (map_eq_rec (op' a') y').symm
          (matches_mono (R := F) (E := G) (f := fun b => Option.some (op a b))
            (g := fun b => Option.some (op' a' b)) (fun b b' r' => e a a' b b' r r') y y' g)))
    x x' h

/-- Pairs of agreeing machines agree, for operations that turn related items into related items. The
machines may stop. -/
theorem agree_pair {O : Type u} {O' : Type u'} {P : Type v} {P' : Type v'} {Q : Type w}
    {Q' : Type w'} {S : Type x} {S' : Type x'} {T : Type y} {T' : Type y'} {E : O → O' → Prop}
    {F : P → P' → Prop} {G : Q → Q' → Prop} {op : O → P → Q} {op' : O' → P' → Q'}
    (e : ∀ a a' b b', E a a' → F b b' → G (op a b) (op' a' b')) {M : Machine O S}
    {M' : Machine O' S'} {N : Machine P T} {N' : Machine P' T'} (h : Agree E M M')
    (g : Agree F N N') : Agree G (pair op M N) (pair op' M' N') := fun k =>
  Eq.subst (motive := fun x => Matches G x ((pair op' M' N').readout k))
    (readout_pair op M N k).symm
    (Eq.subst (motive := Matches G _) (readout_pair op' M' N' k).symm
      (matches_both e _ _ _ _ (h k) (g k)))

end Omega.Machine

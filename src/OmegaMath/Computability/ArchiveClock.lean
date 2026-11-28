module
prelude
public import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Data.Int

/-! Omega original.

Finite replay gives an explicit decoder for archive costs that are constant on
each archive fiber.
-/

noncomputable section

namespace Omega.Computability

open Omega

/-- Replay recorded action and reading pairs from one start. A mismatch or
    illegal action returns no cost. A legal matching run returns its total. -/
@[expose] public def replayArchiveClock {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (archive : List (PProd Action Reading))
    (initial : State) : Option Int :=
  List.rec (motive := fun _ => State → Option Int)
    (fun _ => Option.some Int.zero)
    (fun entry _ suffix state =>
      Option.casesOn (motive := fun _ => Option Int) (step state entry.fst)
        Option.none (fun next =>
          Bool.rec (motive := fun _ => Option Int) Option.none
            (Option.map (cost state entry.fst).add (suffix next.fst))
            (sameReading next.snd entry.snd)))
    archive initial

/-- Use the last successful replay in the indexed set of allowed starts. -/
@[expose] public def recoverFiniteArchive {Archive : Type u} {Cost : Type v}
    (replay : Archive → Nat → Option Cost) (starts : Nat) (archive : Archive) : Option Cost :=
  Nat.rec (motive := fun _ => Option Cost) Option.none
    (fun index earlier =>
      Option.casesOn (motive := fun _ => Option Cost) (replay archive index) earlier Option.some)
    starts

private theorem none_not_some {Cost : Type u} (cost : Cost)
    (h : Eq (Option.none : Option Cost) (Option.some cost)) : False :=
  Eq.subst (motive := fun value =>
    Option.casesOn (motive := fun _ => Prop) value True (fun _ => False)) h True.intro

private theorem correct_at_archive {Archive : Type u} {Cost : Type v}
    (replay : Archive → Nat → Option Cost) (archive : Archive) (starts : Nat) :
    let Correct := fun bound =>
      ∀ index cost, Nat.lt index bound → Eq (replay archive index) (Option.some cost) →
        Eq (recoverFiniteArchive replay bound archive) (Option.some cost)
    let Agrees := fun bound =>
      ∀ i j x y, Nat.lt i bound → Nat.lt j bound →
        Eq (replay archive i) (Option.some x) → Eq (replay archive j) (Option.some y) → Eq x y
    Agrees starts → Correct starts :=
  Nat.rec
    (motive := fun bound =>
      (∀ i j x y, Nat.lt i bound → Nat.lt j bound →
        Eq (replay archive i) (Option.some x) → Eq (replay archive j) (Option.some y) → Eq x y) →
      ∀ index cost, Nat.lt index bound → Eq (replay archive index) (Option.some cost) →
        Eq (recoverFiniteArchive replay bound archive) (Option.some cost))
    (fun _ index _ invalid _ => False.elim (Nat.not_succ_le_zero index invalid))
    (fun previous ih agrees index cost lt feasible =>
      let last := replay archive previous
      let earlier := recoverFiniteArchive replay previous archive
      have asksEarlier : Nat.lt index previous →
          Eq earlier (Option.some cost) :=
        fun ltEarly => ih
          (fun a b x y ha hb => agrees a b x y (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb))
          index cost ltEarly feasible
      have differsAtLast (missing : Eq last Option.none) (sameIndex : Nat.le previous index) : False :=
        let equalIndex := Nat.le_antisymm (Nat.le_of_succ_le_succ lt) sameIndex
        none_not_some cost
          (missing.symm.trans ((congrArg (replay archive) equalIndex.symm).trans feasible))
      Option.casesOn (motive := fun choice => Eq last choice →
        Eq (Option.casesOn (motive := fun _ => Option Cost) choice earlier Option.some) (Option.some cost))
        last
        (fun none => (Omega.Arithmetic.le_or_lt previous index).elim
          (fun sameIndex => False.elim (differsAtLast none sameIndex)) asksEarlier)
        (fun value some => congrArg Option.some
          (agrees previous index value cost (Nat.le_refl previous.succ) lt some feasible))
        rfl)
    starts

/-- The explicit finite replay decoder recovers every compatible clock exactly
    when all successful replays of each archive agree. -/
public theorem recoverFiniteArchive_correct_iff {Archive : Type u} {Cost : Type v}
    (replay : Archive → Nat → Option Cost) (starts : Nat) :
    Iff
      (∀ archive index cost, Nat.lt index starts → Eq (replay archive index) (Option.some cost) →
        Eq (recoverFiniteArchive replay starts archive) (Option.some cost))
      (∀ archive i j x y, Nat.lt i starts → Nat.lt j starts →
        Eq (replay archive i) (Option.some x) → Eq (replay archive j) (Option.some y) → Eq x y) :=
  Iff.intro
    (fun correct archive i j x y hi hj hx hy =>
      congrArg (fun value : Option Cost => value.getD x)
        ((correct archive i x hi hx).symm.trans (correct archive j y hj hy)))
    (fun agreed archive => correct_at_archive replay archive starts (agreed archive))

end Omega.Computability

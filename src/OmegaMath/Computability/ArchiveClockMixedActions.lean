/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockUniformRadius
import all OmegaMath.Computability.ArchiveClockUniformRadius

/-! Omega original.

A two-state clock can agree on each repeated action and accumulate an
unbounded gap when the actions alternate.
-/

namespace Omega.Computability
@[expose] public section
open Omega

private def toggleStep (state : Bool) (_ : Bool) : Option (PProd Bool Bool) :=
  .some (.mk (match state with | .false => .true | .true => .false) .false)

private def toggleCost (state act : Bool) : Int :=
  match state, act with
  | .false, .false => Int.two
  | .true, .true => Int.two
  | _, _ => Int.one

private def twoActions (first second : Bool) : List (PProd Bool Bool) :=
  .cons (.mk first .false) (.cons (.mk second .false) .nil)

private def three : Int := Int.two.add Int.one
private def four : Int := Int.two.add Int.two

private theorem unary_costs_match (act state : Bool) :
    archiveEnds toggleStep toggleCost (twoActions act act) state state three :=
  match act, state with
  | .false, .false =>
    ⟨⟨.true, .false⟩, rfl, rfl, Int.one, ⟨⟨.false, .false⟩, rfl, rfl, Int.zero, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  | .false, .true =>
    ⟨⟨.false, .false⟩, rfl, rfl, Int.two, ⟨⟨.true, .false⟩, rfl, rfl, Int.zero, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  | .true, .false =>
    ⟨⟨.true, .false⟩, rfl, rfl, Int.two, ⟨⟨.false, .false⟩, rfl, rfl, Int.zero, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  | .true, .true =>
    ⟨⟨.false, .false⟩, rfl, rfl, Int.one, ⟨⟨.true, .false⟩, rfl, rfl, Int.zero, ⟨rfl, rfl⟩, rfl⟩, rfl⟩

private theorem mixed_gap :
    archiveWeightedWalk toggleStep toggleCost (twoActions .false .true)
      (.mk .false .true) (.mk .false .true) Int.two :=
  ⟨four, Int.two,
    ⟨⟨.true, .false⟩, rfl, rfl, Int.two, ⟨⟨.false, .false⟩, rfl, rfl, Int.zero, ⟨rfl, rfl⟩, rfl⟩, rfl⟩,
    ⟨⟨.false, .false⟩, rfl, rfl, Int.one, ⟨⟨.true, .false⟩, rfl, rfl, Int.zero, ⟨rfl, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩

private def matchReading (left right : Bool) : Bool :=
  match left, right with
  | .false, .false => .true
  | .true, .true => .true
  | _, _ => .false

private def toggleStarts : List Bool := .cons .false (.cons .true .nil)

private theorem matchReading_correct (left right : Bool) :
    Iff (Eq (matchReading left right) .true) (Eq left right) :=
  match left, right with
  | .false, .false => Iff.intro (fun _ => rfl) (fun _ => rfl)
  | .true, .true => Iff.rfl
  | .false, .true => Iff.rfl
  | .true, .false => Iff.intro (fun h => h.symm) (fun h => h.symm)

private theorem toggleCost_values (state act : Bool) :
    Or (Eq (toggleCost state act) Int.one) (Eq (toggleCost state act) Int.two) :=
  match state, act with
  | .false, .false => Or.inr rfl
  | .true, .true => Or.inr rfl
  | .false, .true => Or.inl rfl
  | .true, .false => Or.inl rfl

private theorem mixed_no_radius (r : Nat) :
    Not (HasUniformArchiveDecoder toggleStep toggleCost matchReading toggleStarts r) :=
  fun accepted =>
  let pair : PProd Bool Bool := .mk .false .true
  let initial : archiveWeightedWalk toggleStep toggleCost .nil pair pair Int.zero :=
    ⟨Int.zero, Int.zero, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  let allPairs := (decoder_iff_all_pair_gaps toggleStep toggleCost matchReading toggleStarts r).mp accepted
  let limit := allPairs .zero (.succ .zero) .false .true rfl rfl
  let equal := bounded_replays_force_closed_archive_zero toggleStep toggleCost
    matchReading matchReading_correct initial mixed_gap (Int.ofNat (r.add r)) limit
  Eq.subst (motive := fun cost => match cost with | .ofNat .zero => False | _ => True) equal True.intro

/-- Both single-action loops return to their starts with cost three.
Alternating the actions gives a closed return with signed gap two,
which rules out every finite uniform radius. -/
theorem archive_unary_agreement_allows_unbounded_mixed_gap :
    Exists (fun step : Bool → Bool → Option (PProd Bool Bool) =>
    Exists (fun cost : Bool → Bool → Int =>
    Exists (fun sameReading : Bool → Bool → Bool =>
      And (∀ a b, Iff (Eq (sameReading a b) .true) (Eq a b))
      (And (∀ state act, Or (Eq (cost state act) Int.one) (Eq (cost state act) Int.two))
      (And (∀ act state, archiveEnds step cost
        (List.cons (.mk act .false) (List.cons (.mk act .false) .nil)) state state (Int.two.add Int.one))
      (And (archiveWeightedWalk step cost
        (List.cons (.mk .false .false) (List.cons (.mk .true .false) .nil))
        (.mk .false .true) (.mk .false .true) Int.two)
      (∀ r, Not (HasUniformArchiveDecoder step cost sameReading
        (List.cons .false (List.cons .true .nil)) r)))))))) :=
  ⟨toggleStep, toggleCost, matchReading, matchReading_correct, toggleCost_values,
    unary_costs_match, mixed_gap, mixed_no_radius⟩

end
end Omega.Computability

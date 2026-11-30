module
prelude
public import OmegaInit.TacticsExtra
public import OmegaInit.Data.List.Notation
public import OmegaInit.Prelude

namespace ExtraTacticsConsumer

public theorem iterateZero (a : Prop) (h : a) : a := by
  iterate 0 fail
  exact h

public theorem iterateHex {a b : Prop} : a → b → a := by
  iterate 0x2 intro
  assumption

public theorem iterateUntilFailure {a b : Prop} : a → b → b := by
  iterate intro
  assumption

public theorem dependentBranches (c : Prop) [Omega.Decidable c] : Omega.Or c (Not c) := by
  if h : c then exact Omega.Or.inl h else exact Omega.Or.inr h

public theorem anonymousBranches (c a : Prop) [Omega.Decidable c] (h : a) : a := by
  if c then exact h else exact h

public theorem namedGoals (c a : Prop) [Omega.Decidable c] (h : a) : a := by
  if c then _ else ?neg
  case pos => exact h
  case neg => exact h

public theorem reverseAtHyp {α : Type} {x y : α} (P : α → Prop)
    (key : Omega.Eq x y) (h : P y) : P x := by
  rw_mod_cast (occs := .all) [← key] at h
  exact h

public theorem chainedRules {α : Type} {x y z : α} (P : α → Prop)
    (a : Omega.Eq x y) (b : Omega.Eq y z) (h : P z) : P x := by
  rw_mod_cast [a, b]
  exact h

public theorem rewriteUnderBinder {α : Type} {x y : α} (P : α → α → Prop)
    (key : Omega.Eq x y) (h : ∀ u, P u y) : ∀ u, P u x := by
  rw_mod_cast [key]
  exact h

public theorem firstOccurrence {α : Type} {x y : α} (P : α → α → Prop)
    (key : Omega.Eq x y) (h : P y x) : P x x := by
  rw_mod_cast (occs := .pos [1]) [key]
  exact h

public theorem excludeFirstOccurrence {α : Type} {x y : α} (P : α → α → Prop)
    (key : Omega.Eq x y) (h : P x y) : P x x := by
  rw_mod_cast (occs := .neg [1]) [key]
  exact h

#check iterateZero
#check iterateHex
#check iterateUntilFailure
#check dependentBranches
#check anonymousBranches
#check namedGoals
#check reverseAtHyp
#check chainedRules
#check rewriteUnderBinder
#check firstOccurrence
#check excludeFirstOccurrence

end ExtraTacticsConsumer

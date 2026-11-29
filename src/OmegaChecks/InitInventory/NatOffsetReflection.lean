module
public import Init.Grind.Offset
public import Lean

/-! The six positive and five negative natural-number offset propagators require
only two reflection principles. Zero and unit offsets recover the full principles
from each rule. The converse uses natural-number order without propositional extensionality. -/

namespace OmegaChecks.InitBoundaries.NatOffsetReflection
open Lean.Grind

private abbrev unsatLeLo := _root_.Lean.Grind.Nat.unsat_le_lo
private abbrev unsatLoLo := _root_.Lean.Grind.Nat.unsat_lo_lo
private abbrev unsatLoRo := _root_.Lean.Grind.Nat.unsat_lo_ro

public def Positive : Prop := ∀ a b : Nat, a ≤ b → (a ≤ b) = True
public def Negative : Prop := ∀ a b : Nat, ¬ a ≤ b → (a ≤ b) = False

public theorem positiveLeft : (type_of% @_root_.Lean.Grind.Nat.lo_eq_true_of_lo) ↔ Positive :=
  ⟨fun h a b => h a b 0 0 rfl,
   fun p u _ _ _ cert h => p _ _ (Nat.le_trans (Nat.add_le_add_left (of_decide_eq_true cert) u) h)⟩

public theorem positiveDrop : (type_of% @_root_.Lean.Grind.Nat.le_eq_true_of_lo) ↔ Positive :=
  ⟨fun h a b => h a b 0, fun p _ _ _ h => p _ _ (Nat.le_trans (Nat.le_add_right ..) h)⟩

public theorem positiveDirect : (type_of% @_root_.Lean.Grind.Nat.le_eq_true_of_le) ↔ Positive :=
  Iff.rfl

public theorem positiveCross : (type_of% @_root_.Lean.Grind.Nat.ro_eq_true_of_lo) ↔ Positive :=
  ⟨fun h a b => h a b 0 0, fun p _ _ _ _ h => p _ _ (Nat.le_trans (Nat.le_add_right ..)
    (Nat.le_trans h (Nat.le_add_right ..)))⟩

public theorem positiveGrow : (type_of% @_root_.Lean.Grind.Nat.ro_eq_true_of_le) ↔ Positive :=
  ⟨fun h a b => h a b 0, fun p _ _ _ h => p _ _ (Nat.le_trans h (Nat.le_add_right ..))⟩

public theorem positiveRight : (type_of% @_root_.Lean.Grind.Nat.ro_eq_true_of_ro) ↔ Positive :=
  ⟨fun h a b => h a b 0 0 rfl,
   fun p _ v _ _ cert h => p _ _ (Nat.le_trans h (Nat.add_le_add_left (of_decide_eq_true cert) v))⟩

private theorem ofSuccessors (step : ∀ a b : Nat, a ≤ b → (b+1 ≤ a) = False) : Negative := by
  intro a b denied
  cases a with
  | zero => exact False.elim (denied (Nat.zero_le b))
  | succ a => exact step b a (Nat.le_of_lt_succ (Nat.lt_of_not_ge denied))

public theorem negativeLeft : (type_of% @_root_.Lean.Grind.Nat.lo_eq_false_of_le) ↔ Negative :=
  ⟨fun h => ofSuccessors (fun a b => h a b 1 rfl),
   fun p u v k cert le => p _ _ (unsatLeLo u v k cert le)⟩

public theorem negativeDrop : (type_of% @_root_.Lean.Grind.Nat.le_eq_false_of_lo) ↔ Negative :=
  ⟨fun h a b no => h b a 1 rfl (Nat.lt_of_not_ge no),
   fun p u v k cert le => p _ _ (fun rev => unsatLeLo v u k cert rev le)⟩

public theorem negativeBoth : (type_of% @_root_.Lean.Grind.Nat.lo_eq_false_of_lo) ↔ Negative :=
  ⟨fun h a b no => h b a 1 0 rfl (Nat.lt_of_not_ge no),
   fun p u v i j cert le => p _ _ (unsatLoLo u v i j cert le)⟩

public theorem negativeRight : (type_of% @_root_.Lean.Grind.Nat.ro_eq_false_of_lo) ↔ Negative :=
  ⟨fun h a b no => h b a 1 0 rfl (Nat.lt_of_not_ge no),
   fun p u v i j cert le => p _ _ (unsatLoRo u v i j cert le)⟩

public theorem negativeCross : (type_of% @_root_.Lean.Grind.Nat.lo_eq_false_of_ro) ↔ Negative :=
  ⟨fun h => ofSuccessors (fun a b => h a b 0 1 rfl),
   fun p u v i j cert le => p _ _ (fun rev => unsatLoRo v u j i cert rev le)⟩

open Lean in
public def equivalences : List (Name × Name × Name) := [
  (``Lean.Grind.Nat.lo_eq_true_of_lo, ``Positive, ``positiveLeft),
  (``Lean.Grind.Nat.le_eq_true_of_lo, ``Positive, ``positiveDrop),
  (``Lean.Grind.Nat.le_eq_true_of_le, ``Positive, ``positiveDirect),
  (``Lean.Grind.Nat.ro_eq_true_of_lo, ``Positive, ``positiveCross),
  (``Lean.Grind.Nat.ro_eq_true_of_le, ``Positive, ``positiveGrow),
  (``Lean.Grind.Nat.ro_eq_true_of_ro, ``Positive, ``positiveRight),
  (``Lean.Grind.Nat.lo_eq_false_of_le, ``Negative, ``negativeLeft),
  (``Lean.Grind.Nat.le_eq_false_of_lo, ``Negative, ``negativeDrop),
  (``Lean.Grind.Nat.lo_eq_false_of_lo, ``Negative, ``negativeBoth),
  (``Lean.Grind.Nat.ro_eq_false_of_lo, ``Negative, ``negativeRight),
  (``Lean.Grind.Nat.lo_eq_false_of_ro, ``Negative, ``negativeCross)]

end OmegaChecks.InitBoundaries.NatOffsetReflection

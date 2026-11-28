module
import all Init.Data.Order.MinMaxOn
public import Init.Data.Order.Lemmas

namespace OmegaChecks.InitPort.Alternatives
open Std

public theorem minOn_eq_or : type_of% @_root_.minOn_eq_or := by
  intro _ _ _ _ f x y
  by_cases h : f x ≤ f y
  · exact Or.inl (_root_.minOn_eq_left h)
  · exact Or.inr (_root_.minOn_eq_right h)

public theorem minOn_eq_right_of_lt : type_of% @_root_.minOn_eq_right_of_lt := by
  intros
  exact _root_.minOn_eq_right (Std.not_le_of_gt ‹_›)

public theorem minOn_assoc : type_of% @_root_.minOn_assoc := by
  intro _ _ _ _ _ f x y z
  by_cases xy : f x ≤ f y
  · rw [_root_.minOn_eq_left xy]
    by_cases yz : f y ≤ f z
    · rw [_root_.minOn_eq_left yz, _root_.minOn_eq_left (Std.le_trans xy yz), _root_.minOn_eq_left xy]
    · rw [_root_.minOn_eq_right yz]
  · rw [_root_.minOn_eq_right xy]
    by_cases yz : f y ≤ f z
    · rw [_root_.minOn_eq_left yz, _root_.minOn_eq_right xy]
    · have xz : ¬ f x ≤ f z := fun h => xy (Std.le_trans h (Std.le_of_not_ge yz))
      rw [_root_.minOn_eq_right yz, _root_.minOn_eq_right xz]

public theorem minOn_eq_min : type_of% @_root_.minOn_eq_min := by
  intro _ _ _ _ _ _ _ _ f a b hf
  by_cases h : f a ≤ f b
  · exact (_root_.minOn_eq_left h).trans (LawfulOrderLeftLeaningMin.min_eq_left a b (hf.mp h)).symm
  · exact (_root_.minOn_eq_right h).trans (LawfulOrderLeftLeaningMin.min_eq_right a b (fun hab => h (hf.mpr hab))).symm

public theorem apply_maxOn_le_iff : type_of% @_root_.apply_maxOn_le_iff := by
  intro _ _ _ _ _ f x y b
  constructor
  · intro h
    exact ⟨Std.le_trans _root_.left_le_apply_maxOn h, Std.le_trans _root_.right_le_apply_maxOn h⟩
  · intro h
    cases _root_.maxOn_eq_or (f := f) (x := x) (y := y) with
    | inl e => rw [e]; exact h.left
    | inr e => rw [e]; exact h.right

public theorem maxOn_eq_ite : type_of% @_root_.maxOn_eq_ite := by
  intro _ _ _ _ f a b
  by_cases h : f b ≤ f a
  · exact (_root_.maxOn_eq_left h).trans (ite_eq_left h).symm
  · exact (_root_.maxOn_eq_right h).trans (ite_eq_right h).symm

public theorem maxOn_eq_max : type_of% @_root_.maxOn_eq_max := by
  intro _ _ _ _ _ _ _ _ f a b hf
  by_cases h : f b ≤ f a
  · exact (_root_.maxOn_eq_left h).trans (LawfulOrderLeftLeaningMax.max_eq_left a b (hf.mp h)).symm
  · exact (_root_.maxOn_eq_right h).trans (LawfulOrderLeftLeaningMax.max_eq_right a b (fun hba => h (hf.mpr hba))).symm

end OmegaChecks.InitPort.Alternatives

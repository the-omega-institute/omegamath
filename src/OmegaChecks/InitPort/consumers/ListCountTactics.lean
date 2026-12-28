import OmegaInit.Data.List.Nat.Count
import OmegaInit.Data.List.Lemmas

example : type_of% @Omega.List.length_tail := by
  intros
  simp

example : type_of% @Omega.List.le_countP_tail := by
  intros
  grind

example : type_of% @Omega.List.countP_set := by
  intros
  grind

example : type_of% @Omega.List.count_set := by
  intros
  grind

example : type_of% @Omega.List.countP_replace := by
  intros
  grind

example : type_of% @Omega.List.count_replace := by
  intros
  grind

example : type_of% @Omega.List.count_insert := by
  intros
  grind

example : type_of% @Omega.List.le_count_tail := by
  intros
  grind

example : type_of% @Omega.List.contains_eq_mem := by
  intros
  simp

example : type_of% @Omega.List.replace_of_not_mem := by
  intros
  simp_all

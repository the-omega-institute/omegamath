module
public import Init.Data.List.Nat.TakeDrop
public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.Nat.MinMax

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.List
export _root_.List (getElem_drop getElem_drop' getElem_take getElem_take' length_take length_take_le' length_take_of_le lt_length_drop take_take)
end Omega.List

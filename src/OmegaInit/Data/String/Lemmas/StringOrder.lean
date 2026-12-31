module
public import Init.Data.String.Lemmas.StringOrder
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (instIsLinearOrder instLawfulOrderLT le_antisymm le_refl le_total le_trans lt_asymm lt_irrefl lt_trans ne_of_lt not_le)
end Omega.String

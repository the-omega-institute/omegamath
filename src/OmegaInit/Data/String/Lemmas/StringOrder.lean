module
public import Init.Data.String.Lemmas.StringOrder
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (le_antisymm le_refl le_total le_trans lt_asymm lt_trans not_le)
end Omega.String

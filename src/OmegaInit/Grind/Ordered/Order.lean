module
public import Init.Grind.Ordered.Order
public import OmegaInit.Data.Order.Classes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Grind.LinearOrder
export _root_.Lean.Grind.LinearOrder (lt_of_not_le)
end Omega.Lean.Grind.LinearOrder
namespace Omega.Lean.Grind.Preorder
export _root_.Lean.Grind.Preorder (le_of_lt lt_irrefl lt_of_le_of_lt lt_of_lt_of_le lt_trans ne_of_gt ne_of_lt not_ge_of_lt not_gt_of_lt)
end Omega.Lean.Grind.Preorder

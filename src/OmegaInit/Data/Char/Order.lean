module
public import Init.Data.Char.Order
public import OmegaInit.Data.Char.Basic
public import OmegaInit.Data.Order.Classes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Char
export _root_.Char (instIsLinearOrder instLawfulOrderLT)
end Omega.Char

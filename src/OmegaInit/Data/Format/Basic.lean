module
public import Init.Data.Format.Basic
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.String.Bootstrap

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Format.FlattenBehavior.allOrNone.elim Std.Format.FlattenBehavior.fill.elim)
end Omega
namespace Omega.Std
export _root_.Std (Format)
end Omega.Std
namespace Omega.Std.Format
export _root_.Std.Format (FlattenBehavior align append bracket casesOn group instAppend line nest nil paren rec recOn tag text)
end Omega.Std.Format
namespace Omega.Std.Format.FlattenBehavior
export _root_.Std.Format.FlattenBehavior (allOrNone casesOn ctorElim ctorElimType ctorIdx fill noConfusion noConfusionType rec recOn)
end Omega.Std.Format.FlattenBehavior

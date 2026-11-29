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
export _root_.Std (Format ToFormat format)
end Omega.Std
namespace Omega.Std.Format
export _root_.Std.Format (FlattenBehavior align append bracket bracketFill casesOn fill group instAppend joinSep line nest nil paren rec recOn tag text)
end Omega.Std.Format
namespace Omega.Std.Format.FlattenBehavior
export _root_.Std.Format.FlattenBehavior (allOrNone casesOn ctorElim ctorElimType ctorIdx fill noConfusion noConfusionType rec recOn)
end Omega.Std.Format.FlattenBehavior
namespace Omega.Std.ToFormat
export _root_.Std.ToFormat (casesOn format mk rec recOn)
end Omega.Std.ToFormat

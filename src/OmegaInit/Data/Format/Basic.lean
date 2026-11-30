module
public import Init.Data.Format.Basic
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.String.Bootstrap

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Format.FlattenBehavior.allOrNone.elim Std.Format.FlattenBehavior.fill.elim Std.Format.brecOn.go Std.Format.instBEqFlattenAllowability.beq Std.Format.instBEqFlattenBehavior.beq Std.instInhabitedFormat.default)
end Omega
namespace Omega.Std
export _root_.Std (Format ToFormat format instInhabitedFormat instToFormatFormat instToFormatString)
end Omega.Std
namespace Omega.Std.Format
export _root_.Std.Format (FlattenAllowability FlattenBehavior MonadPrettyFormat align append below bracket bracketFill brecOn casesOn defWidth fill group instAppend instBEqFlattenAllowability instBEqFlattenBehavior joinSep line nest nil paren pretty prettyM rec recOn sbracket tag text)
end Omega.Std.Format
namespace Omega.Std.Format.FlattenAllowability
export _root_.Std.Format.FlattenAllowability (allow casesOn ctorIdx disallow rec recOn shouldFlatten)
end Omega.Std.Format.FlattenAllowability
namespace Omega.Std.Format.FlattenBehavior
export _root_.Std.Format.FlattenBehavior (allOrNone casesOn ctorElim ctorElimType ctorIdx fill noConfusion noConfusionType rec recOn)
end Omega.Std.Format.FlattenBehavior
namespace Omega.Std.Format.MonadPrettyFormat
export _root_.Std.Format.MonadPrettyFormat (casesOn currColumn endTags mk pushNewline pushOutput rec recOn startTag)
end Omega.Std.Format.MonadPrettyFormat
namespace Omega.Std.Format.instInhabitedSpaceResult
export _root_.Std.Format.instInhabitedSpaceResult (default)
end Omega.Std.Format.instInhabitedSpaceResult
namespace Omega.Std.ToFormat
export _root_.Std.ToFormat (casesOn format mk rec recOn)
end Omega.Std.ToFormat

module
public import Init.Data.Format.Basic
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.String.Bootstrap

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Format.FlattenAllowability.allow.elim Std.Format.FlattenAllowability.allow.inj Std.Format.FlattenAllowability.allow.noConfusion Std.Format.FlattenAllowability.allow.sizeOf_spec Std.Format.FlattenAllowability.disallow.elim Std.Format.FlattenAllowability.disallow.sizeOf_spec Std.Format.FlattenBehavior.allOrNone.elim Std.Format.FlattenBehavior.allOrNone.sizeOf_spec Std.Format.FlattenBehavior.fill.elim Std.Format.FlattenBehavior.fill.sizeOf_spec Std.Format.MonadPrettyFormat.mk.noConfusion Std.Format.align.elim Std.Format.align.inj Std.Format.align.noConfusion Std.Format.align.sizeOf_spec Std.Format.append.elim Std.Format.append.inj Std.Format.append.noConfusion Std.Format.append.sizeOf_spec Std.Format.brecOn.eq Std.Format.brecOn.go Std.Format.group.elim Std.Format.group.inj Std.Format.group.noConfusion Std.Format.group.sizeOf_spec Std.Format.instBEqFlattenAllowability.beq Std.Format.instBEqFlattenBehavior.beq Std.Format.instInhabitedFlattenBehavior.default Std.Format.line.elim Std.Format.line.sizeOf_spec Std.Format.nest.elim Std.Format.nest.inj Std.Format.nest.noConfusion Std.Format.nest.sizeOf_spec Std.Format.nil.elim Std.Format.nil.sizeOf_spec Std.Format.tag.elim Std.Format.tag.inj Std.Format.tag.noConfusion Std.Format.tag.sizeOf_spec Std.Format.text.elim Std.Format.text.inj Std.Format.text.noConfusion Std.Format.text.sizeOf_spec Std.ToFormat.mk.noConfusion Std.instInhabitedFormat.default)
end Omega
namespace Omega.Std
export _root_.Std (Format ToFormat format instInhabitedFormat instToFormatFormat instToFormatString)
end Omega.Std
namespace Omega.Std.Format
export _root_.Std.Format (FlattenAllowability FlattenBehavior MonadPrettyFormat align append below bracket bracketFill brecOn casesOn ctorElim ctorElimType ctorIdx defIndent defUnicode defWidth fill group indentD instAppend instBEqFlattenAllowability instBEqFlattenBehavior instCoeString instInhabitedFlattenBehavior isEmpty isNil join joinSep joinSuffix line nest nestD nil noConfusion noConfusionType paren prefixJoin pretty prettyM rec recOn sbracket tag text)
end Omega.Std.Format
namespace Omega.Std.Format.FlattenAllowability
export _root_.Std.Format.FlattenAllowability (allow casesOn ctorElim ctorElimType ctorIdx disallow noConfusion noConfusionType rec recOn shouldFlatten)
end Omega.Std.Format.FlattenAllowability
namespace Omega.Std.Format.FlattenBehavior
export _root_.Std.Format.FlattenBehavior (allOrNone casesOn ctorElim ctorElimType ctorIdx fill noConfusion noConfusionType rec recOn)
end Omega.Std.Format.FlattenBehavior
namespace Omega.Std.Format.MonadPrettyFormat
export _root_.Std.Format.MonadPrettyFormat (casesOn ctorIdx currColumn endTags mk noConfusion noConfusionType pushNewline pushOutput rec recOn startTag)
end Omega.Std.Format.MonadPrettyFormat
namespace Omega.Std.Format.instInhabitedSpaceResult
export _root_.Std.Format.instInhabitedSpaceResult (default)
end Omega.Std.Format.instInhabitedSpaceResult
namespace Omega.Std.ToFormat
export _root_.Std.ToFormat (casesOn ctorIdx format mk noConfusion noConfusionType rec recOn)
end Omega.Std.ToFormat

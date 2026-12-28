module
public import Init.Data.String.TakeDrop
public import OmegaInit.Data.String.Substring

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (all drop dropEnd dropEndWhile dropPrefix dropPrefix? dropSuffix dropSuffix? dropWhile endsWith isPrefixOf nextUntil nextWhile revAll skipPrefix? skipPrefixWhile skipSuffix? skipSuffixWhile startsWith stripPrefix take takeEnd takeEndWhile takeWhile trimAscii trimAsciiEnd trimAsciiStart)
end Omega.String
namespace Omega.String.Internal
export _root_.String.Internal (dropImpl dropRightImpl isPrefixOfImpl nextWhileImpl trimImpl)
end Omega.String.Internal
namespace Omega.String.Pos
export _root_.String.Pos (revSkip? revSkipWhile skip? skipWhile)
end Omega.String.Pos
namespace Omega.String.Pos.Raw
export _root_.String.Pos.Raw (nextUntil nextWhile)
end Omega.String.Pos.Raw
namespace Omega.String.Slice
export _root_.String.Slice (dropRight takeRight trim trimLeft trimRight)
end Omega.String.Slice

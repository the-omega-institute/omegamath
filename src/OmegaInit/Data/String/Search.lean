module
public import Init.Data.String.Search
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (any back back? contains find find? front front? isInt isNat lines replace revFind? split splitInclusive toInt! toInt? toNat! toNat?)
end Omega.String
namespace Omega.String.Internal
export _root_.String.Internal (anyImpl containsImpl frontImpl posOfImpl)
end Omega.String.Internal
namespace Omega.String.Pos
export _root_.String.Pos (find find? revFind?)
end Omega.String.Pos
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (find find? revFind?)
end Omega.String.Slice.Pos

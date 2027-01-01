module
public import Init.Data.String.Bootstrap
public import OmegaInit.Data.UInt.BasicAux
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.utf8Encode.eq_1 String.push.match_1)
end Omega
namespace Omega.Char
export _root_.Char (toString)
end Omega.Char
namespace Omega.String
export _root_.String (instInhabited instOfNatRaw push singleton)
end Omega.String
namespace Omega.String.Internal
export _root_.String.Internal (any append atEnd capitalize contains drop dropRight extract foldl front get getUTF8Byte intercalate isEmpty isPrefixOf length next nextWhile offsetOfPos posOf pushn trim ugetUTF8Byte)
end Omega.String.Internal
namespace Omega.String.Pos.Raw.Internal
export _root_.String.Pos.Raw.Internal (min sub)
end Omega.String.Pos.Raw.Internal
namespace Omega.Substring.Raw.Internal
export _root_.Substring.Raw.Internal (all beq drop extract front get isEmpty prev takeWhile toString)
end Omega.Substring.Raw.Internal

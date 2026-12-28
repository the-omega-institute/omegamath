module
public import Init.Data.Format.Instances
public import OmegaInit.Data.ToString.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (instToFormatArray instToFormatList instToFormatOfToString instToFormatOption instToFormatProd instToFormatProd.match_1 instToFormatRaw)
end Omega
namespace Omega.List
export _root_.List (format)
end Omega.List
namespace Omega.Option
export _root_.Option (format)
end Omega.Option
namespace Omega.String
export _root_.String (toFormat)
end Omega.String

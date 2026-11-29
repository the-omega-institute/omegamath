module
public import Init.Ext
public import OmegaInit.Core
public import OmegaInit.Data.Array.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Unit.ext)
end Omega
namespace Omega.Array
export _root_.Array (ext_iff)
end Omega.Array
namespace Omega.Char
export _root_.Char (ext_iff)
end Omega.Char
namespace Omega.MProd
export _root_.MProd (ext ext_iff)
end Omega.MProd
namespace Omega.PLift
export _root_.PLift (ext ext_iff)
end Omega.PLift
namespace Omega.PProd
export _root_.PProd (ext ext_iff)
end Omega.PProd
namespace Omega.PSigma
export _root_.PSigma (ext ext_iff)
end Omega.PSigma
namespace Omega.PULift
export _root_.PULift (ext ext_iff)
end Omega.PULift
namespace Omega.PUnit
export _root_.PUnit (ext_iff)
end Omega.PUnit
namespace Omega.Prod
export _root_.Prod (ext ext_iff)
end Omega.Prod
namespace Omega.Sigma
export _root_.Sigma (ext ext_iff)
end Omega.Sigma
namespace Omega.Subtype
export _root_.Subtype (ext_iff)
end Omega.Subtype
namespace Omega.Thunk
export _root_.Thunk (ext ext_iff)
end Omega.Thunk
namespace Omega.ULift
export _root_.ULift (ext ext_iff)
end Omega.ULift

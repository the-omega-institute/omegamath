module
public import Init.System.Platform
public import OmegaInit.Data.Nat.Div.Basic
public import OmegaInit.SimpLemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.System.Platform
export _root_.System.Platform (eight_dvd_numBits eight_le_numBits getIsEmscripten getIsLinux getIsOSX getIsWindows getTarget instNeZeroNatNumBits isEmscripten isLinux isOSX isWindows le_numBits numBits_le numBits_pos sixteen_le_numBits target)
end Omega.System.Platform
namespace Omega.System.Platform.Internal
export _root_.System.Platform.Internal (getHardwareConcurrency)
end Omega.System.Platform.Internal
namespace Omega.System.Platform.System.Platform
export _root_.System.Platform.System.Platform (dvd_numBits numBits_dvd sixteen_dvd_numBits)
end Omega.System.Platform.System.Platform

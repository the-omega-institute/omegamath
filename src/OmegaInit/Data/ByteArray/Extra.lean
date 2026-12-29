module
public import Init.Data.ByteArray.Extra
public import OmegaInit.Data.ByteArray.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.ByteArray
export _root_.ByteArray (toUInt64BE! toUInt64LE!)
end Omega.ByteArray

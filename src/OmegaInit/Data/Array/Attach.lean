module
public import Init.Data.Array.Attach
public import OmegaInit.Data.Array.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Array
export _root_.Array (attach attachWith size_attachWith size_unattach toList_attach toList_attachWith toList_unattach unattach unattach_attach)
end Omega.Array
namespace Omega.List
export _root_.List (attach_toArray)
end Omega.List

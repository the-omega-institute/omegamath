module
public import Init.Data.List.Attach
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Prelude
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.attach_cons.match_1 List.pmap.match_1 wfParam.eq_1)
end Omega
namespace Omega.List
export _root_.List (attach attachWith attachWith_cons attachWith_eq_map_attach length_attachWith pmap unattach unattach_attachWith)
end Omega.List

module
public import Init.WFComputable
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Acc.ndrec.eq_1 Acc.ndrecC.eq_1 Acc.ndrecOn.eq_1 Acc.ndrecOnC.eq_1 WellFounded.fixF.eq_1)
end Omega
namespace Omega.Acc
export _root_.Acc (ndrecC ndrecOnC ndrecOn_eq_ndrecOnC ndrec_eq_ndrecC recC rec_eq_recC wfRel)
end Omega.Acc
namespace Omega.WellFounded
export _root_.WellFounded (fixC fixFC fixF_eq_fixFC fix_eq_fixC)
end Omega.WellFounded

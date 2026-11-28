module
public import Init.Data.Range.Polymorphic.PRange
public import OmegaInit.Data.Range.Polymorphic.UpwardEnumerable
public import OmegaInit.SizeOf

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Rcc.HasRcoIntersection.mk.noConfusion Std.Rcc.mk.inj Std.Rcc.mk.noConfusion Std.Rcc.mk.sizeOf_spec Std.Rci.HasRcoIntersection.mk.noConfusion Std.Rci.mk.inj Std.Rci.mk.noConfusion Std.Rci.mk.sizeOf_spec Std.Rco.HasRcoIntersection.mk.noConfusion Std.Rco.mk.inj Std.Rco.mk.noConfusion Std.Rco.mk.sizeOf_spec Std.Ric.HasRcoIntersection.mk.noConfusion Std.Ric.mk.inj Std.Ric.mk.noConfusion Std.Ric.mk.sizeOf_spec Std.Rii.mk.sizeOf_spec Std.Rio.HasRcoIntersection.mk.noConfusion Std.Rio.mk.inj Std.Rio.mk.noConfusion Std.Rio.mk.sizeOf_spec Std.Roc.HasRcoIntersection.mk.noConfusion Std.Roc.mk.inj Std.Roc.mk.noConfusion Std.Roc.mk.sizeOf_spec Std.Roi.HasRcoIntersection.mk.noConfusion Std.Roi.mk.inj Std.Roi.mk.noConfusion Std.Roi.mk.sizeOf_spec Std.Roo.HasRcoIntersection.mk.noConfusion Std.Roo.mk.inj Std.Roo.mk.noConfusion Std.Roo.mk.sizeOf_spec Std.instDecidableEqRcc.decEq Std.instDecidableEqRci.decEq Std.instDecidableEqRco.decEq Std.instDecidableEqRic.decEq Std.instDecidableEqRii.decEq Std.instDecidableEqRio.decEq Std.instDecidableEqRoc.decEq Std.instDecidableEqRoi.decEq Std.instDecidableEqRoo.decEq)
end Omega
namespace Omega.Std
export _root_.Std (Rcc Rci Rco Ric Rii Rio Roc Roi Roo instDecidableEqRcc instDecidableEqRci instDecidableEqRco instDecidableEqRic instDecidableEqRii instDecidableEqRio instDecidableEqRoc instDecidableEqRoi instDecidableEqRoo «term*...*» «term*...<_» «term*...=_» «term*..._» «term_...*» «term_...<_» «term_...=_» «term_..._» «term_<...*» «term_<...<_» «term_<...=_» «term_<..._»)
end Omega.Std
namespace Omega.Std.Rcc
export _root_.Std.Rcc (HasRcoIntersection LawfulRcoIntersection casesOn ctorIdx instDecidableMemOfDecidableLE instMembershipOfLE lower mk noConfusion noConfusionType rec recOn upper)
end Omega.Std.Rcc
namespace Omega.Std.Rcc.HasRcoIntersection
export _root_.Std.Rcc.HasRcoIntersection (casesOn ctorIdx intersection mk noConfusion noConfusionType rec recOn)
end Omega.Std.Rcc.HasRcoIntersection
namespace Omega.Std.Rcc.LawfulRcoIntersection
export _root_.Std.Rcc.LawfulRcoIntersection (casesOn mem_intersection_iff mk rec recOn)
end Omega.Std.Rcc.LawfulRcoIntersection
namespace Omega.Std.Rci
export _root_.Std.Rci (HasRcoIntersection LawfulRcoIntersection casesOn ctorIdx instDecidableMemOfDecidableLE instMembershipOfLE lower mk noConfusion noConfusionType rec recOn)
end Omega.Std.Rci
namespace Omega.Std.Rci.HasRcoIntersection
export _root_.Std.Rci.HasRcoIntersection (casesOn ctorIdx intersection mk noConfusion noConfusionType rec recOn)
end Omega.Std.Rci.HasRcoIntersection
namespace Omega.Std.Rci.LawfulRcoIntersection
export _root_.Std.Rci.LawfulRcoIntersection (casesOn mem_intersection_iff mk rec recOn)
end Omega.Std.Rci.LawfulRcoIntersection
namespace Omega.Std.Rco
export _root_.Std.Rco (HasRcoIntersection LawfulRcoIntersection casesOn ctorIdx instDecidableMemOfDecidableLEOfDecidableLT instMembershipOfLEOfLT lower mk noConfusion noConfusionType rec recOn upper)
end Omega.Std.Rco
namespace Omega.Std.Rco.HasRcoIntersection
export _root_.Std.Rco.HasRcoIntersection (casesOn ctorIdx intersection mk noConfusion noConfusionType rec recOn)
end Omega.Std.Rco.HasRcoIntersection
namespace Omega.Std.Rco.LawfulRcoIntersection
export _root_.Std.Rco.LawfulRcoIntersection (casesOn mem_intersection_iff mk rec recOn)
end Omega.Std.Rco.LawfulRcoIntersection
namespace Omega.Std.Ric
export _root_.Std.Ric (HasRcoIntersection LawfulRcoIntersection casesOn ctorIdx instDecidableMemOfDecidableLE instMembershipOfLE mk noConfusion noConfusionType rec recOn upper)
end Omega.Std.Ric
namespace Omega.Std.Ric.HasRcoIntersection
export _root_.Std.Ric.HasRcoIntersection (casesOn ctorIdx intersection mk noConfusion noConfusionType rec recOn)
end Omega.Std.Ric.HasRcoIntersection
namespace Omega.Std.Ric.LawfulRcoIntersection
export _root_.Std.Ric.LawfulRcoIntersection (casesOn mem_intersection_iff mk rec recOn)
end Omega.Std.Ric.LawfulRcoIntersection
namespace Omega.Std.Rii
export _root_.Std.Rii (casesOn ctorIdx instDecidableMem instMembership mk noConfusion noConfusionType rec recOn)
end Omega.Std.Rii
namespace Omega.Std.Rio
export _root_.Std.Rio (HasRcoIntersection LawfulRcoIntersection casesOn ctorIdx instDecidableMemOfDecidableLT instMembershipOfLT mk noConfusion noConfusionType rec recOn upper)
end Omega.Std.Rio
namespace Omega.Std.Rio.HasRcoIntersection
export _root_.Std.Rio.HasRcoIntersection (casesOn ctorIdx intersection mk noConfusion noConfusionType rec recOn)
end Omega.Std.Rio.HasRcoIntersection
namespace Omega.Std.Rio.LawfulRcoIntersection
export _root_.Std.Rio.LawfulRcoIntersection (casesOn mem_intersection_iff mk rec recOn)
end Omega.Std.Rio.LawfulRcoIntersection
namespace Omega.Std.Roc
export _root_.Std.Roc (HasRcoIntersection LawfulRcoIntersection casesOn ctorIdx instDecidableMemOfDecidableLEOfDecidableLT instMembershipOfLEOfLT lower mk noConfusion noConfusionType rec recOn upper)
end Omega.Std.Roc
namespace Omega.Std.Roc.HasRcoIntersection
export _root_.Std.Roc.HasRcoIntersection (casesOn ctorIdx intersection mk noConfusion noConfusionType rec recOn)
end Omega.Std.Roc.HasRcoIntersection
namespace Omega.Std.Roc.LawfulRcoIntersection
export _root_.Std.Roc.LawfulRcoIntersection (casesOn mem_intersection_iff mk rec recOn)
end Omega.Std.Roc.LawfulRcoIntersection
namespace Omega.Std.Roi
export _root_.Std.Roi (HasRcoIntersection LawfulRcoIntersection casesOn ctorIdx instDecidableMemOfDecidableLT instMembershipOfLT lower mk noConfusion noConfusionType rec recOn)
end Omega.Std.Roi
namespace Omega.Std.Roi.HasRcoIntersection
export _root_.Std.Roi.HasRcoIntersection (casesOn ctorIdx intersection mk noConfusion noConfusionType rec recOn)
end Omega.Std.Roi.HasRcoIntersection
namespace Omega.Std.Roi.LawfulRcoIntersection
export _root_.Std.Roi.LawfulRcoIntersection (casesOn mem_intersection_iff mk rec recOn)
end Omega.Std.Roi.LawfulRcoIntersection
namespace Omega.Std.Roo
export _root_.Std.Roo (HasRcoIntersection LawfulRcoIntersection casesOn ctorIdx instDecidableMemOfDecidableLT instMembershipOfLT lower mk noConfusion noConfusionType rec recOn upper)
end Omega.Std.Roo
namespace Omega.Std.Roo.HasRcoIntersection
export _root_.Std.Roo.HasRcoIntersection (casesOn ctorIdx intersection mk noConfusion noConfusionType rec recOn)
end Omega.Std.Roo.HasRcoIntersection
namespace Omega.Std.Roo.LawfulRcoIntersection
export _root_.Std.Roo.LawfulRcoIntersection (casesOn mem_intersection_iff mk rec recOn)
end Omega.Std.Roo.LawfulRcoIntersection
namespace Omega.Std.Rxc
export _root_.Std.Rxc (IsAlwaysFinite)
end Omega.Std.Rxc
namespace Omega.Std.Rxc.IsAlwaysFinite
export _root_.Std.Rxc.IsAlwaysFinite (casesOn finite mk rec recOn)
end Omega.Std.Rxc.IsAlwaysFinite
namespace Omega.Std.Rxi
export _root_.Std.Rxi (IsAlwaysFinite)
end Omega.Std.Rxi
namespace Omega.Std.Rxi.IsAlwaysFinite
export _root_.Std.Rxi.IsAlwaysFinite (casesOn finite mk rec recOn)
end Omega.Std.Rxi.IsAlwaysFinite
namespace Omega.Std.Rxo
export _root_.Std.Rxo (IsAlwaysFinite)
end Omega.Std.Rxo
namespace Omega.Std.Rxo.IsAlwaysFinite
export _root_.Std.Rxo.IsAlwaysFinite (casesOn finite mk rec recOn)
end Omega.Std.Rxo.IsAlwaysFinite

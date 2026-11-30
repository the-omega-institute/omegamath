module
public import Init.MetaTypes
public import OmegaInit.Core

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Meta.EtaStructMode.all.elim Lean.Meta.EtaStructMode.none.elim Lean.Meta.EtaStructMode.notClasses.elim Lean.Meta.TransparencyMode.all.elim Lean.Meta.TransparencyMode.default.elim Lean.Meta.TransparencyMode.implicit.elim Lean.Meta.TransparencyMode.instances.elim Lean.Meta.TransparencyMode.none.elim Lean.Meta.TransparencyMode.reducible.elim)
end Omega
namespace Omega.Lean.Meta
export _root_.Lean.Meta (EtaStructMode Occurrences TransparencyMode)
end Omega.Lean.Meta
namespace Omega.Lean.Meta.EtaStructMode
export _root_.Lean.Meta.EtaStructMode (all casesOn ctorElim ctorElimType ctorIdx noConfusion noConfusionType none notClasses rec recOn)
end Omega.Lean.Meta.EtaStructMode
namespace Omega.Lean.Meta.Occurrences
export _root_.Lean.Meta.Occurrences (all casesOn neg pos rec recOn)
end Omega.Lean.Meta.Occurrences
namespace Omega.Lean.Meta.TransparencyMode
export _root_.Lean.Meta.TransparencyMode (all casesOn ctorElim ctorElimType ctorIdx default implicit instances noConfusion noConfusionType none rec recOn reducible)
end Omega.Lean.Meta.TransparencyMode

module
public import Init.Data.Order.PackageFactories
public import OmegaInit.Data.Order.Factories
public import OmegaInit.Data.Order.FactoriesExtra
public import OmegaInit.Data.Order.Lemmas
public import OmegaInit.Data.Order.LemmasExtra

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std
export _root_.Std (LinearOrderPackage LinearPreorderPackage PartialOrderPackage PreorderPackage instDecidableLE instDecidableLT)
end Omega.Std
namespace Omega.Std.LinearOrderPackage
export _root_.Std.LinearOrderPackage (casesOn le_antisymm mk ofLE rec recOn toIsLinearOrder toLawfulOrderMax toLawfulOrderMin toLinearPreorderPackage toMax toMin toPartialOrderPackage)
end Omega.Std.LinearOrderPackage
namespace Omega.Std.LinearPreorderPackage
export _root_.Std.LinearPreorderPackage (casesOn le_total mk ofLE rec recOn toIsLinearPreorder toLawfulOrderOrd toOrd toPreorderPackage)
end Omega.Std.LinearPreorderPackage
namespace Omega.Std.Packages
export _root_.Std.Packages (LinearOrderOfLEArgs LinearPreorderOfLEArgs PartialOrderOfLEArgs PreorderOfLEArgs)
end Omega.Std.Packages
namespace Omega.Std.Packages.LinearOrderOfLEArgs
export _root_.Std.Packages.LinearOrderOfLEArgs (casesOn le_antisymm max max_eq min min_eq mk rec recOn toLinearPreorderOfLEArgs toPartialOrderOfLEArgs)
end Omega.Std.Packages.LinearOrderOfLEArgs
namespace Omega.Std.Packages.LinearPreorderOfLEArgs
export _root_.Std.Packages.LinearPreorderOfLEArgs (casesOn isGE_compare isLE_compare le_total mk ord rec recOn toPreorderOfLEArgs)
end Omega.Std.Packages.LinearPreorderOfLEArgs
namespace Omega.Std.Packages.PartialOrderOfLEArgs
export _root_.Std.Packages.PartialOrderOfLEArgs (casesOn le_antisymm mk rec recOn toPreorderOfLEArgs)
end Omega.Std.Packages.PartialOrderOfLEArgs
namespace Omega.Std.Packages.PreorderOfLEArgs
export _root_.Std.Packages.PreorderOfLEArgs (beq beq_iff_le_and_ge casesOn decidableLE decidableLT le le_refl le_trans lt lt_iff mk rec recOn)
end Omega.Std.Packages.PreorderOfLEArgs
namespace Omega.Std.PartialOrderPackage
export _root_.Std.PartialOrderPackage (casesOn le_antisymm mk ofLE rec recOn toIsPartialOrder toPreorderPackage)
end Omega.Std.PartialOrderPackage
namespace Omega.Std.PreorderPackage
export _root_.Std.PreorderPackage (casesOn decidableLE decidableLT mk ofLE rec recOn toBEq toIsPreorder toLE toLT toLawfulOrderBEq toLawfulOrderLT)
end Omega.Std.PreorderPackage

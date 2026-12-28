module
public import Init.Data.Order.PackageFactories
public import OmegaInit.Data.Order.Factories
public import OmegaInit.Data.Order.FactoriesExtra
public import OmegaInit.Data.Order.Lemmas
public import OmegaInit.Data.Order.LemmasExtra

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.LinearOrderPackage.mk.noConfusion Std.LinearPreorderPackage.mk.noConfusion Std.Packages.LinearOrderOfLEArgs.mk.inj Std.Packages.LinearOrderOfLEArgs.mk.noConfusion Std.Packages.LinearOrderOfLEArgs.mk.sizeOf_spec Std.Packages.LinearOrderOfOrdArgs.mk.inj Std.Packages.LinearOrderOfOrdArgs.mk.noConfusion Std.Packages.LinearOrderOfOrdArgs.mk.sizeOf_spec Std.Packages.LinearPreorderOfLEArgs.mk.inj Std.Packages.LinearPreorderOfLEArgs.mk.noConfusion Std.Packages.LinearPreorderOfLEArgs.mk.sizeOf_spec Std.Packages.LinearPreorderOfOrdArgs.mk.inj Std.Packages.LinearPreorderOfOrdArgs.mk.noConfusion Std.Packages.LinearPreorderOfOrdArgs.mk.sizeOf_spec Std.Packages.PartialOrderOfLEArgs.mk.inj Std.Packages.PartialOrderOfLEArgs.mk.noConfusion Std.Packages.PartialOrderOfLEArgs.mk.sizeOf_spec Std.Packages.PreorderOfLEArgs.mk.inj Std.Packages.PreorderOfLEArgs.mk.noConfusion Std.Packages.PreorderOfLEArgs.mk.sizeOf_spec Std.PartialOrderPackage.mk.noConfusion Std.PreorderPackage.mk.noConfusion)
end Omega
namespace Omega.Std
export _root_.Std (LinearOrderPackage LinearPreorderPackage PartialOrderPackage PreorderPackage instDecidableLE instDecidableLT)
end Omega.Std
namespace Omega.Std.FactoryInstances
export _root_.Std.FactoryInstances (beqOfDecidableLE decidableLTOfLE instLawfulOrderBEqOfDecidableLE instLawfulOrderLeftLeaningMaxOfOrd instLawfulOrderLeftLeaningMinOfOrd instLawfulOrderOrdOfDecidableLE instMaxOfOrd instMinOfOrd instOrdOfDecidableLE)
end Omega.Std.FactoryInstances
namespace Omega.Std.LinearOrderPackage
export _root_.Std.LinearOrderPackage (casesOn ctorIdx le_antisymm mk noConfusion noConfusionType ofLE ofOrd rec recOn toIsLinearOrder toLawfulOrderMax toLawfulOrderMin toLinearPreorderPackage toMax toMin toPartialOrderPackage)
end Omega.Std.LinearOrderPackage
namespace Omega.Std.LinearPreorderPackage
export _root_.Std.LinearPreorderPackage (casesOn ctorIdx le_total mk noConfusion noConfusionType ofLE ofOrd rec recOn toIsLinearPreorder toLawfulOrderOrd toOrd toPreorderPackage)
end Omega.Std.LinearPreorderPackage
namespace Omega.Std.OrientedCmp
export _root_.Std.OrientedCmp (of_gt_iff_lt)
end Omega.Std.OrientedCmp
namespace Omega.Std.Packages
export _root_.Std.Packages (LinearOrderOfLEArgs LinearOrderOfOrdArgs LinearPreorderOfLEArgs LinearPreorderOfOrdArgs PartialOrderOfLEArgs PreorderOfLEArgs)
end Omega.Std.Packages
namespace Omega.Std.Packages.LinearOrderOfLEArgs
export _root_.Std.Packages.LinearOrderOfLEArgs (casesOn ctorIdx le_antisymm max max_eq min min_eq mk noConfusion noConfusionType rec recOn toLinearPreorderOfLEArgs toPartialOrderOfLEArgs)
end Omega.Std.Packages.LinearOrderOfLEArgs
namespace Omega.Std.Packages.LinearOrderOfOrdArgs
export _root_.Std.Packages.LinearOrderOfOrdArgs (casesOn ctorIdx eq_of_compare max max_eq min min_eq mk noConfusion noConfusionType rec recOn toLinearPreorderOfOrdArgs)
end Omega.Std.Packages.LinearOrderOfOrdArgs
namespace Omega.Std.Packages.LinearPreorderOfLEArgs
export _root_.Std.Packages.LinearPreorderOfLEArgs (casesOn ctorIdx isGE_compare isLE_compare le_total mk noConfusion noConfusionType ord rec recOn toPreorderOfLEArgs)
end Omega.Std.Packages.LinearPreorderOfLEArgs
namespace Omega.Std.Packages.LinearPreorderOfOrdArgs
export _root_.Std.Packages.LinearPreorderOfOrdArgs (beq beq_iff casesOn ctorIdx decidableLE decidableLT lawfulOrderOrd le lt lt_iff mk noConfusion noConfusionType ord rec recOn transOrd)
end Omega.Std.Packages.LinearPreorderOfOrdArgs
namespace Omega.Std.Packages.PartialOrderOfLEArgs
export _root_.Std.Packages.PartialOrderOfLEArgs (casesOn ctorIdx le_antisymm mk noConfusion noConfusionType rec recOn toPreorderOfLEArgs)
end Omega.Std.Packages.PartialOrderOfLEArgs
namespace Omega.Std.Packages.PreorderOfLEArgs
export _root_.Std.Packages.PreorderOfLEArgs (beq beq_iff_le_and_ge casesOn ctorIdx decidableLE decidableLT le le_refl le_trans lt lt_iff mk noConfusion noConfusionType rec recOn)
end Omega.Std.Packages.PreorderOfLEArgs
namespace Omega.Std.PartialOrderPackage
export _root_.Std.PartialOrderPackage (casesOn ctorIdx le_antisymm mk noConfusion noConfusionType ofLE rec recOn toIsPartialOrder toPreorderPackage)
end Omega.Std.PartialOrderPackage
namespace Omega.Std.PreorderPackage
export _root_.Std.PreorderPackage (casesOn ctorIdx decidableLE decidableLT mk noConfusion noConfusionType ofLE rec recOn toBEq toIsPreorder toLE toLT toLawfulOrderBEq toLawfulOrderLT)
end Omega.Std.PreorderPackage

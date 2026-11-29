module
public import Init.Data.Float.Model.Unpacked.Round
public import OmegaInit.Data.Float.Model.Format.Basic
public import OmegaInit.Data.Float.Model.Unpacked.Basic
public import OmegaInit.Data.Float.Model.Unpacked.Sign

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float.Model.UnpackedFloat.Accuracy.exact.elim Float.Model.UnpackedFloat.Accuracy.exact.sizeOf_spec Float.Model.UnpackedFloat.Accuracy.inexact.elim Float.Model.UnpackedFloat.Accuracy.inexact.inj Float.Model.UnpackedFloat.Accuracy.inexact.noConfusion Float.Model.UnpackedFloat.Accuracy.inexact.sizeOf_spec Float.Model.UnpackedFloat.Accuracy.roundToNearestEven.match_1 Float.Model.UnpackedFloat.ExtendedMantissa.accuracy.match_1 Float.Model.UnpackedFloat.ExtendedMantissa.mk.inj Float.Model.UnpackedFloat.ExtendedMantissa.mk.noConfusion Float.Model.UnpackedFloat.ExtendedMantissa.mk.sizeOf_spec Float.Model.UnpackedFloat.normalize.match_1 Float.Model.UnpackedFloat.round.match_1 Float.Model.UnpackedFloat.roundWithAccuracy.match_1)
end Omega
namespace Omega.Float.Model.UnpackedFloat
export _root_.Float.Model.UnpackedFloat (Accuracy ExtendedMantissa decreaseExponent normalize round roundWithAccuracy shiftToExponent shiftToTargetExponent)
end Omega.Float.Model.UnpackedFloat
namespace Omega.Float.Model.UnpackedFloat.Accuracy
export _root_.Float.Model.UnpackedFloat.Accuracy (casesOn ctorElim ctorElimType ctorIdx exact inexact noConfusion noConfusionType rec recOn roundToNearestEven)
end Omega.Float.Model.UnpackedFloat.Accuracy
namespace Omega.Float.Model.UnpackedFloat.ExtendedMantissa
export _root_.Float.Model.UnpackedFloat.ExtendedMantissa (accuracy casesOn ctorIdx instHShiftRightNat mantissa mk noConfusion noConfusionType ofMantissaAndAccuracy rec recOn roundBit roundedMantissa shiftRightOne stickyBit)
end Omega.Float.Model.UnpackedFloat.ExtendedMantissa

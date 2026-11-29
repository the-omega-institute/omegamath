module
public import Init.Data.Float.Model.Unpacked.Basic
public import OmegaInit.Data.Float.Model.Unpacked.Sign
public import OmegaInit.Data.Int.Repr

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float.Model.UnpackedFloat.finite.elim Float.Model.UnpackedFloat.finite.inj Float.Model.UnpackedFloat.finite.noConfusion Float.Model.UnpackedFloat.finite.sizeOf_spec Float.Model.UnpackedFloat.infinity.elim Float.Model.UnpackedFloat.infinity.inj Float.Model.UnpackedFloat.infinity.noConfusion Float.Model.UnpackedFloat.infinity.sizeOf_spec Float.Model.UnpackedFloat.notANumber.elim Float.Model.UnpackedFloat.notANumber.sizeOf_spec Float.Model.UnpackedFloat.zero.elim Float.Model.UnpackedFloat.zero.inj Float.Model.UnpackedFloat.zero.noConfusion Float.Model.UnpackedFloat.zero.sizeOf_spec Float.Model.instBEqUnpackedFloat.beq Float.Model.instBEqUnpackedFloat.beq.match_1 Float.Model.instReprUnpackedFloat.repr)
end Omega
namespace Omega.Float.Model
export _root_.Float.Model (UnpackedFloat instBEqUnpackedFloat instReprUnpackedFloat)
end Omega.Float.Model
namespace Omega.Float.Model.UnpackedFloat
export _root_.Float.Model.UnpackedFloat (casesOn ctorElim ctorElimType ctorIdx finite infinity noConfusion noConfusionType notANumber rec recOn zero)
end Omega.Float.Model.UnpackedFloat

module
public import Init.Data.Float.Model.Unpacked.Sign
public import OmegaInit.Data.BitVec.Basic
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.Ord.Basic
public import OmegaInit.Data.Repr

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float.Model.UnpackedFloat.Sign.instMul.match_1 Float.Model.UnpackedFloat.Sign.instNeg.match_1 Float.Model.UnpackedFloat.Sign.negative.elim Float.Model.UnpackedFloat.Sign.negative.sizeOf_spec Float.Model.UnpackedFloat.Sign.positive.elim Float.Model.UnpackedFloat.Sign.positive.sizeOf_spec Float.Model.UnpackedFloat.instReprSign.repr)
end Omega
namespace Omega.Float.Model.UnpackedFloat
export _root_.Float.Model.UnpackedFloat (Sign instDecidableEqSign instReprSign)
end Omega.Float.Model.UnpackedFloat
namespace Omega.Float.Model.UnpackedFloat.Sign
export _root_.Float.Model.UnpackedFloat.Sign (apply casesOn ctorElim ctorElimType ctorIdx instDiv instMul instNeg instOrd negative noConfusion noConfusionType ofBitVec ofNat ofNat_ctorIdx positive rec recOn toBitVec)
end Omega.Float.Model.UnpackedFloat.Sign

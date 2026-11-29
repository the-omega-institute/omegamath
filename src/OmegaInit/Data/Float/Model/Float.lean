module
public import Init.Data.Float.Model.Float
public import OmegaInit.Data.Float.Model.Format.Valid
public import OmegaInit.Data.Float.Model.Unpacked.Operations
public import OmegaInit.Data.Float.Model.Unpacked.Pack.Lemmas
public import OmegaInit.Data.Order.Factories

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float.Model.mk.inj Float.Model.mk.noConfusion Float.Model.mk.sizeOf_spec Float.instDecidableEqModel.decEq Float.instDecidableEqModel.decEq.match_1)
end Omega
namespace Omega.Float
export _root_.Float (Model instDecidableEqModel)
end Omega.Float
namespace Omega.Float.Model
export _root_.Float.Model (abs add beq casesOn compare ctorIdx div fma inf instAdd instBEq instDecidableLE instDecidableLT instDiv instInhabited instLE instLT instMax instMin instMul instNeg instSub isFinite isInf isNaN le lt mk mul nan neg noConfusion noConfusionType ofBits ofISize ofInt ofInt16 ofInt32 ofInt64 ofInt8 ofNat ofScientific ofUInt16 ofUInt32 ofUInt64 ofUInt8 ofUSize pack rec recOn sqrt sub toBits toISize toInt16 toInt32 toInt64 toInt8 toUInt16 toUInt32 toUInt64 toUInt8 toUSize unpack valid)
end Omega.Float.Model

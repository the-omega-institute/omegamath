module
public import Init.Data.FloatArray.Basic
public import OmegaInit.Data.Float.Float
public import OmegaInit.Data.ToString.Extra
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (FloatArray FloatArray.instBEq.beq FloatArray.mk.inj FloatArray.mk.noConfusion FloatArray.mk.sizeOf_spec instToStringFloatArray)
end Omega
namespace Omega.FloatArray
export _root_.FloatArray (casesOn ctorIdx data empty emptyWithCapacity ext ext_iff foldl foldlM foldlMUnsafe forIn forInUnsafe get get! get? instBEq instEmptyCollection instForInFloatOfMonad instGetElemNatFloatLtSize instGetElemUSizeFloatLtNatToNatSize instInhabited isEmpty markLinear markLinear_eq mk noConfusion noConfusionType propagateMark propagateMark_eq push rec recOn set set! size toList uget uset usize)
end Omega.FloatArray
namespace Omega.List
export _root_.List (toFloatArray)
end Omega.List

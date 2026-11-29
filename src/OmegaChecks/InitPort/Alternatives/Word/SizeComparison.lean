module
import all Init.Data.UInt.IntToBitVec
import all Init.Data.SInt.IntToBitVec

/-! Width transport for the proposition equalities used by both int_toBitVec simplifiers. -/

namespace OmegaChecks.InitPort.Alternatives

private theorem uintLeCast {a b : USize} {n : Nat} (h : System.Platform.numBits = n) :
    (a ≤ b) = (a.toBitVec.cast h ≤ b.toBitVec.cast h) := by
  cases h
  rfl

public theorem USize.le_iff_toBitVec32_le._simp_1 :
    type_of% @_root_.USize.le_iff_toBitVec32_le._simp_1 := fun h => uintLeCast h

public theorem USize.le_iff_toBitVec64_le._simp_1 :
    type_of% @_root_.USize.le_iff_toBitVec64_le._simp_1 := fun h => uintLeCast h

private theorem uintLtCast {a b : USize} {n : Nat} (h : System.Platform.numBits = n) :
    (a < b) = (a.toBitVec.cast h < b.toBitVec.cast h) := by
  cases h
  rfl

public theorem USize.lt_iff_toBitVec32_lt._simp_1 :
    type_of% @_root_.USize.lt_iff_toBitVec32_lt._simp_1 := fun h => uintLtCast h

public theorem USize.lt_iff_toBitVec64_lt._simp_1 :
    type_of% @_root_.USize.lt_iff_toBitVec64_lt._simp_1 := fun h => uintLtCast h

private theorem sintLeCast {a b : ISize} {n : Nat} (h : System.Platform.numBits = n) :
    (a ≤ b) = ((a.toBitVec.cast h).sle (b.toBitVec.cast h) = true) := by
  cases h
  rfl

public theorem ISize.le_iff_toBitVec32_sle._simp_1 :
    type_of% @_root_.ISize.le_iff_toBitVec32_sle._simp_1 := fun h => sintLeCast h

public theorem ISize.le_iff_toBitVec64_sle._simp_1 :
    type_of% @_root_.ISize.le_iff_toBitVec64_sle._simp_1 := fun h => sintLeCast h

private theorem sintLtCast {a b : ISize} {n : Nat} (h : System.Platform.numBits = n) :
    (a < b) = ((a.toBitVec.cast h).slt (b.toBitVec.cast h) = true) := by
  cases h
  rfl

public theorem ISize.lt_iff_toBitVec32_slt._simp_1 :
    type_of% @_root_.ISize.lt_iff_toBitVec32_slt._simp_1 := fun h => sintLtCast h

public theorem ISize.lt_iff_toBitVec64_slt._simp_1 :
    type_of% @_root_.ISize.lt_iff_toBitVec64_slt._simp_1 := fun h => sintLtCast h

end OmegaChecks.InitPort.Alternatives

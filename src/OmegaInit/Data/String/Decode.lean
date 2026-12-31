module
public import Init.Data.String.Decode
public import OmegaInit.Data.ByteArray.Basic
public import OmegaInit.Data.UInt.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ByteArray.utf8DecodeChar.congr_simp ByteArray.utf8DecodeChar.eq_1 ByteArray.utf8DecodeChar?.FirstByte ByteArray.utf8DecodeChar?.FirstByte.done.elim ByteArray.utf8DecodeChar?.FirstByte.done.sizeOf_spec ByteArray.utf8DecodeChar?.FirstByte.invalid.elim ByteArray.utf8DecodeChar?.FirstByte.invalid.sizeOf_spec ByteArray.utf8DecodeChar?.FirstByte.oneMore.elim ByteArray.utf8DecodeChar?.FirstByte.oneMore.sizeOf_spec ByteArray.utf8DecodeChar?.FirstByte.threeMore.elim ByteArray.utf8DecodeChar?.FirstByte.threeMore.sizeOf_spec ByteArray.utf8DecodeChar?.FirstByte.twoMore.elim ByteArray.utf8DecodeChar?.FirstByte.twoMore.sizeOf_spec ByteArray.utf8DecodeChar?.assemble₁ ByteArray.utf8DecodeChar?.assemble₁.congr_simp ByteArray.utf8DecodeChar?.assemble₁.eq_1 ByteArray.utf8DecodeChar?.assemble₂ ByteArray.utf8DecodeChar?.assemble₂.eq_1 ByteArray.utf8DecodeChar?.assemble₂.eq_def ByteArray.utf8DecodeChar?.assemble₂.fun_cases_unfolding ByteArray.utf8DecodeChar?.assemble₂Unchecked ByteArray.utf8DecodeChar?.assemble₂Unchecked.eq_1 ByteArray.utf8DecodeChar?.assemble₃ ByteArray.utf8DecodeChar?.assemble₃.eq_1 ByteArray.utf8DecodeChar?.assemble₃.eq_def ByteArray.utf8DecodeChar?.assemble₃.fun_cases_unfolding ByteArray.utf8DecodeChar?.assemble₃Unchecked ByteArray.utf8DecodeChar?.assemble₃Unchecked.eq_1 ByteArray.utf8DecodeChar?.assemble₄ ByteArray.utf8DecodeChar?.assemble₄.eq_1 ByteArray.utf8DecodeChar?.assemble₄.eq_def ByteArray.utf8DecodeChar?.assemble₄.fun_cases_unfolding ByteArray.utf8DecodeChar?.assemble₄Unchecked ByteArray.utf8DecodeChar?.assemble₄Unchecked.eq_1 ByteArray.utf8DecodeChar?.eq_1 ByteArray.utf8DecodeChar?.eq_def ByteArray.utf8DecodeChar?.fun_cases_unfolding ByteArray.utf8DecodeChar?.isInvalidContinuationByte ByteArray.utf8DecodeChar?.isInvalidContinuationByte.eq_1 ByteArray.utf8DecodeChar?.match_1 ByteArray.utf8DecodeChar?.match_1.congr_eq_1 ByteArray.utf8DecodeChar?.match_1.congr_eq_2 ByteArray.utf8DecodeChar?.match_1.congr_eq_3 ByteArray.utf8DecodeChar?.match_1.congr_eq_4 ByteArray.utf8DecodeChar?.match_1.congr_eq_5 ByteArray.utf8DecodeChar?.parseFirstByte ByteArray.utf8DecodeChar?.parseFirstByte.eq_1 ByteArray.utf8DecodeChar?.parseFirstByte.eq_def ByteArray.utf8DecodeChar?.parseFirstByte.fun_cases_unfolding ByteArray.utf8DecodeChar?.verify₁ ByteArray.utf8DecodeChar?.verify₁.congr_simp ByteArray.utf8DecodeChar?.verify₁.eq_1 ByteArray.utf8DecodeChar?.verify₂ ByteArray.utf8DecodeChar?.verify₂.eq_1 ByteArray.utf8DecodeChar?.verify₃ ByteArray.utf8DecodeChar?.verify₃.eq_1 ByteArray.utf8DecodeChar?.verify₄ ByteArray.utf8DecodeChar?.verify₄.eq_1 ByteArray.validateUTF8At.eq_1 Char.utf8Size.eq_1 Char.utf8Size.eq_def Char.utf8Size.fun_cases_unfolding String.utf8EncodeChar.eq_1 String.utf8EncodeCharFast.eq_1 String.utf8EncodeCharFast.eq_def String.utf8EncodeCharFast.fun_cases_unfolding UInt8.IsUTF8FirstByte.eq_1 UInt8.utf8ByteSize.congr_simp UInt8.utf8ByteSize.eq_1 UInt8.utf8ByteSize.eq_def UInt8.utf8ByteSize.fun_cases_unfolding)
end Omega
namespace Omega.ByteArray
export _root_.ByteArray (add_utf8Size_utf8DecodeChar_le_size eq_of_utf8DecodeChar?_eq_some exists_of_utf8DecodeChar?_eq_some isSome_utf8DecodeChar?_append isUTF8FirstByte_getElem_zero_utf8EncodeChar_append isUTF8FirstByte_of_isSome_utf8DecodeChar? isUTF8FirstByte_of_validateUTF8At le_size_of_utf8DecodeChar?_eq_some lt_size_of_isSome_utf8DecodeChar? lt_size_of_validateUTF8At utf8DecodeChar utf8DecodeChar? utf8DecodeChar?_append_eq_some utf8DecodeChar?_eq_utf8DecodeChar?_extract utf8DecodeChar?_utf8EncodeChar_append utf8DecodeChar_eq_utf8DecodeChar_extract utf8DecodeChar_extract_congr utf8EncodeChar_utf8DecodeChar utf8Size_utf8DecodeChar validateUTF8At validateUTF8At_eq_isSome_utf8DecodeChar?)
end Omega.ByteArray
namespace Omega.ByteArray.utf8DecodeChar?.FirstByte
export _root_.ByteArray.utf8DecodeChar?.FirstByte (casesOn ctorElim ctorElimType ctorIdx done invalid noConfusion noConfusionType oneMore rec recOn threeMore twoMore)
end Omega.ByteArray.utf8DecodeChar?.FirstByte
namespace Omega.Char
export _root_.Char (utf8Size_eq utf8Size_eq_four_iff utf8Size_eq_one_iff utf8Size_eq_three_iff utf8Size_eq_two_iff utf8Size_le_four utf8Size_pos)
end Omega.Char
namespace Omega.List
export _root_.List (utf8DecodeChar?_utf8Encode_cons utf8DecodeChar?_utf8Encode_singleton utf8DecodeChar?_utf8Encode_singleton_append utf8DecodeChar_utf8Encode_cons)
end Omega.List
namespace Omega.String
export _root_.String (length_utf8EncodeChar toByteArray_utf8EncodeChar_of_utf8DecodeChar?_eq_some utf8EncodeCharFast utf8EncodeChar_eq_cons_cons utf8EncodeChar_eq_cons_cons_cons utf8EncodeChar_eq_cons_cons_cons_cons utf8EncodeChar_eq_singleton)
end Omega.String
namespace Omega.UInt8
export _root_.UInt8 (IsUTF8FirstByte instDecidableIsUTF8FirstByte isUTF8FirstByte_getElem_utf8EncodeChar isUTF8FirstByte_getElem_zero_utf8EncodeChar utf8ByteSize utf8ByteSize_pos)
end Omega.UInt8

module
public import Init.Data.String.PosRaw
public import OmegaInit.Data.ByteArray.Basic
public import OmegaInit.Data.Nat.Basic
public import OmegaInit.Data.String.Bootstrap

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (endPos_empty getUTF8Byte getUTF8Byte_eq_getElem getUtf8Byte instDecidableLeRaw instDecidableLtRaw instHAddCharRaw instHAddRaw instHAddRawChar instHAddRaw_1 instHSubRaw instHSubRawChar instLERaw instLTRaw pos_add_char pos_lt_eq rawEndPos_empty)
end Omega.String
namespace Omega.String.Pos.Internal
export _root_.String.Pos.Internal (subImpl)
end Omega.String.Pos.Internal
namespace Omega.String.Pos.Raw
export _root_.String.Pos.Raw (addChar_byteIdx addChar_eq addChar_right_comm addString_eq add_byteIdx add_char_eq add_char_right_comm add_eq byteDistance byteDistance_eq byteIdx_addString byteIdx_add_char byteIdx_add_string byteIdx_char_add byteIdx_dec byteIdx_decreaseBy byteIdx_inc byteIdx_increaseBy byteIdx_mk byteIdx_offsetBy byteIdx_string_add byteIdx_sub_char byteIdx_sub_string byteIdx_unoffsetBy byteIdx_zero byteIdx_zero_addString byteIdx_zero_add_char byteIdx_zero_add_string dec dec_lt dec_lt_iff decreaseBy decreaseBy_zero eq_zero_iff ext ext_iff inc inc_le inc_unoffsetBy_inc increaseBy increaseBy_charUtf8Size increaseBy_zero le_dec le_iff le_of_lt le_refl le_trans lt_iff lt_inc lt_inc_iff lt_of_le_of_lt lt_of_lt_of_le min mk_byteIdx mk_le_mk mk_lt_mk mk_zero ne_of_gt ne_of_lt ne_zero_of_lt offsetBy offsetBy_assoc offsetBy_unoffsetBy_of_le offsetBy_zero offsetBy_zero_left pos_iff_ne_zero sub_byteIdx unoffsetBy unoffsetBy_le_self unoffsetBy_lt_unoffsetBy_of_le_of_lt unoffsetBy_offsetBy unoffsetBy_zero zero_addChar_byteIdx zero_addChar_eq zero_addString_eq zero_add_char_eq zero_add_string_eq)
end Omega.String.Pos.Raw
namespace Omega.String.Pos.Raw.Internal
export _root_.String.Pos.Raw.Internal (minImpl)
end Omega.String.Pos.Raw.Internal

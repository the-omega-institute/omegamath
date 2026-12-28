module
public import Init.Data.Char.Ordinal
public import OmegaInit.Data.Char.Basic
public import OmegaInit.Data.Fin.OverflowAware
public import OmegaInit.Data.Function

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Char
export _root_.Char (coe_ordinal le_iff_ofOrdinal_le le_iff_ordinal_le lt_iff_ofOrdinal_lt lt_iff_ordinal_lt map_ordinal_succ? numCodePoints numSurrogates ofOrdinal ofOrdinal_inj ofOrdinal_injective ofOrdinal_le_of_le ofOrdinal_ordinal ordinal ordinal_inj ordinal_injective ordinal_le_of_le ordinal_ofOrdinal ordinal_zero succ? succ?_eq succMany? succMany?_eq val_ofOrdinal)
end Omega.Char

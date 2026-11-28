module
public import Init.Omega.Int
public import OmegaInit.Data.Fin.Basic
public import OmegaInit.Data.Int.DivMod.Basic
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Int.natAbs.eq_def)
end Omega
namespace Omega.Lean.Omega.Fin
export _root_.Lean.Omega.Fin (le_of_not_lt lt_of_not_le lt_or_gt_of_ne ne_iff_lt_or_gt not_le not_lt ofNat_val_add ofNat_val_mul ofNat_val_natCast ofNat_val_sub)
end Omega.Lean.Omega.Fin
namespace Omega.Lean.Omega.Int
export _root_.Lean.Omega.Int (add_congr add_le_iff_le_sub add_le_zero_iff_le_neg add_le_zero_iff_le_neg' add_nonneg_iff_neg_le add_nonneg_iff_neg_le' emod_ofNat_nonneg le_add_iff_sub_le le_lt_asymm le_of_ge le_of_not_gt le_of_not_lt lt_le_asymm lt_of_gt lt_of_not_ge lt_of_not_le mul_congr mul_congr_left natAbs_dichotomy natCast_ofNat neg_congr neg_le_natAbs not_le_of_lt not_lt_of_ge not_lt_of_le ofNat_congr ofNat_fst_mk ofNat_le_of_le ofNat_lt_of_lt ofNat_max ofNat_min ofNat_mul_nonneg ofNat_natAbs ofNat_pos ofNat_pos_of_pos ofNat_pow ofNat_shiftLeft_eq ofNat_shiftRight_eq_div_pow ofNat_snd_mk ofNat_sub_dichotomy ofNat_sub_eq_zero ofNat_sub_sub pos_pow_of_pos sub_congr)
end Omega.Lean.Omega.Int
namespace Omega.Lean.Omega.Nat
export _root_.Lean.Omega.Nat (le_of_ge lt_of_gt)
end Omega.Lean.Omega.Nat
namespace Omega.Lean.Omega.Prod
export _root_.Lean.Omega.Prod (fst_mk of_lex of_not_lex snd_mk)
end Omega.Lean.Omega.Prod

module
public import Init.Data.Fin.Lemmas
public import OmegaInit.Data.Fin.Basic
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.Nat.PowMod
public import OmegaInit.Data.Order.Classes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (False.elim.congr_simp Fin.addCases.eq_1 Fin.cast.congr_simp Fin.castLE.congr_simp Fin.castLT.congr_simp Fin.castSucc.eq_1 Fin.induction.go Fin.induction.go.match_1 Fin.induction.match_1 Fin.mk.inj_iff Fin.ofNat.congr_simp Fin.pred.congr_simp Fin.reverseInduction.go.match_1 Fin.subNat.congr_simp Fin.succRec.match_1 cast.congr_simp)
end Omega
namespace Omega.Fin
export _root_.Fin (addCases addCases_left addCases_right addNat_cast addNat_mk addNat_one addNat_subNat addNat_zero add_def add_ofNat add_one_lt_iff add_one_pos add_zero cases cases_succ cases_succ' cases_zero castAdd_cast castAdd_castAdd castAdd_castLT castAdd_lt castAdd_mk castAdd_natAdd castAdd_zero castLE_castLE castLE_comp_castLE castLE_mk castLE_of_eq castLE_refl castLE_succ castLE_zero castLT_castAdd castLT_castSucc castLT_mk castSucc_castLT castSucc_eq_zero_iff castSucc_fin_succ castSucc_inj castSucc_lt_castSucc_iff castSucc_lt_iff_succ_le castSucc_lt_last castSucc_lt_succ castSucc_mk castSucc_natAdd castSucc_ne_zero_iff castSucc_one castSucc_pos castSucc_succ castSucc_zero cast_addNat cast_addNat_left cast_addNat_right cast_addNat_zero cast_cast cast_castAdd_left cast_castAdd_right cast_castLE cast_castLT cast_castSucc cast_last cast_mk cast_natAdd cast_natAdd_left cast_natAdd_right cast_natAdd_zero cast_refl cast_succ_eq cast_zero coeSucc_eq_succ coe_addNat coe_cast coe_castAdd coe_castLE coe_castLT coe_castSucc coe_mul coe_natAdd coe_pred coe_sub coe_subNat dite_val div_val eq_last_of_not_lt eq_mk_iff_val_eq eq_or_lt_of_le eq_succ_of_ne_zero eq_zero_or_eq_succ eta exists_fin_succ exists_fin_zero ext ext_iff forall_fin_succ forall_fin_zero forall_iff ge_of_eq induction inductionOn induction_succ induction_zero instAssociativeHMul instCommutativeHMul instIsLinearOrder instLawfulOrderLT instNatPow intCast intCast_def is_le is_le' is_lt ite_val last_add_one last_eq_zero_iff last_le_iff last_pos last_zero le_antisymm le_antisymm_iff le_castSucc_iff le_coe_addNat le_coe_natAdd le_def le_last le_of_eq le_of_lt le_or_lt le_refl le_rfl le_total le_trans le_zero_iff lt_asymm lt_def lt_iff_le_and_ne lt_iff_val_lt_val lt_irrefl lt_of_le_of_lt lt_of_lt_of_le lt_or_eq_of_le lt_or_le lt_or_lt_of_ne lt_succ lt_trans mk_eq_zero mk_le_mk mk_le_of_le_val mk_lt_mk mk_lt_of_lt_val mk_one mk_succ_pos mk_val mk_zero mod_def mod_val modn_val mul_assoc mul_comm mul_def mul_ofNat mul_zero natAdd_cast natAdd_castAdd natAdd_castSucc natAdd_eq_addNat natAdd_last natAdd_mk natAdd_natAdd natAdd_subNat_cast ne_of_gt ne_of_lt not_le not_lt not_lt_zero npow ofNat_add ofNat_mul ofNat_self ofNat_sub ofNat_val_eq_self ofNat_zero one_lt_succ_succ one_pos pos' pos_iff_ne_zero pos_iff_nonempty pow_succ pow_zero pred_add_one pred_castSucc_succ pred_eq_iff_eq_succ pred_inj pred_le_pred_iff pred_lt_pred_iff pred_mk pred_mk_succ pred_mk_succ' pred_one pred_succ rev_addNat rev_castAdd rev_castSucc rev_eq rev_inj rev_last rev_le_rev rev_lt_rev rev_rev rev_succ rev_zero subNat_addNat subNat_mk subNat_zero sub_def sub_ofNat sub_self succRec succRecOn succRecOn_succ succRecOn_zero succ_castSucc succ_cast_eq succ_eq_last_succ succ_inj succ_last succ_le_succ_iff succ_lt_succ_iff succ_mk succ_ne_zero succ_one_eq_two succ_pos succ_pred succ_succ_ne_one succ_zero_eq_one val_add val_addNat val_add_one val_add_one_of_lt val_cast val_castAdd val_castLE val_castLT val_castSucc val_eq_zero val_eq_zero_iff val_last val_mk val_mod val_mul val_natAdd val_ne_iff val_ne_zero_iff val_ofNat val_one val_pow val_pred val_rev val_sub val_subNat val_succ val_two val_zero zero_add zero_eq_last_iff zero_eq_mk zero_le zero_lt_one zero_mul zero_ne_one)
end Omega.Fin
namespace Omega.Fin.IntCast
export _root_.Fin.IntCast (instIntCast)
end Omega.Fin.IntCast
namespace Omega.Fin.NatCast
export _root_.Fin.NatCast (instNatCast)
end Omega.Fin.NatCast

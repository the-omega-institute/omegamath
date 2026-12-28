module
public import Init.Data.Nat.Fold
public import OmegaInit.Data.List.FinRange

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Nat.fold_eq_finRange_foldl.match_1)
end Omega
namespace Omega.Eq
export _root_.Eq (congr_simp)
end Omega.Eq
namespace Omega.Nat
export _root_.Nat (all allTR all_congr all_eq_allTR all_eq_finRange_all all_succ all_zero any anyTR any_congr any_eq_anyTR any_eq_finRange_any any_succ any_zero dfold dfoldRev dfoldRev_add dfoldRev_congr dfoldRev_succ dfoldRev_zero dfold_add dfold_congr dfold_succ dfold_zero fold foldRev foldRev_add foldRev_congr foldRev_eq_finRange_foldr foldRev_succ foldRev_zero foldTR fold_add fold_congr fold_eq_finRange_foldl fold_eq_foldTR fold_succ fold_zero)
end Omega.Nat
namespace Omega.Prod
export _root_.Prod (allI anyI foldI)
end Omega.Prod

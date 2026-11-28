module
public import Init.Data.Sum.Lemmas
public import OmegaInit.Data.Sum.Basic
public import OmegaInit.SimpLemmas
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Sum.getLeft?.eq_1 Sum.getLeft?.eq_2 Sum.getRight?.eq_1 Sum.getRight?.eq_2 Sum.inl.inj_iff Sum.inr.inj_iff Sum.isLeft.eq_1 Sum.isLeft.eq_2 Sum.isRight.eq_1 Sum.isRight.eq_2)
end Omega
namespace Omega.Sum
export _root_.Sum (bnot_isLeft bnot_isRight elim_comp_inl elim_comp_inr elim_eq_iff elim_map eq_left_getLeft_of_isLeft eq_right_getRight_of_isRight getLeft?_eq_none_iff getLeft?_eq_some_iff getLeft?_map getLeft?_swap getLeft_eq_iff getRight?_eq_none_iff getRight?_eq_some_iff getRight?_map getRight?_swap getRight_eq_iff inl_getLeft inl_ne_inr inr_getRight inr_ne_inl isLeft_eq_false isLeft_iff isLeft_map isLeft_swap isRight_eq_false isRight_iff isRight_map isRight_swap lex_acc_inl lex_acc_inr lex_wf liftRel_subrelation_lex liftRel_swap_iff map_map not_isLeft not_isRight swap_swap «exists» «forall»)
end Omega.Sum
namespace Omega.Sum.Lex
export _root_.Sum.Lex (mono mono_left mono_right)
end Omega.Sum.Lex
namespace Omega.Sum.LiftRel
export _root_.Sum.LiftRel (lex mono mono_left mono_right swap)
end Omega.Sum.LiftRel

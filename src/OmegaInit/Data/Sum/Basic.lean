module
public import Init.Data.Sum.Basic
public import OmegaInit.Core
public import OmegaInit.PropLemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Sum.getLeft.congr_simp Sum.getLeft.match_1 Sum.getRight.congr_simp Sum.getRight.match_1 Sum.getRight?.match_1 Sum.instBEq.beq Sum.instBEq.beq.eq_1 Sum.instBEq.beq.eq_2 Sum.instBEq.beq.eq_3 Sum.instBEq.beq.eq_def Sum.instBEq.beq.match_1 Sum.instBEq.beq_spec Sum.instBEq.beq_spec_1 Sum.instBEq.beq_spec_2 Sum.instBEq.beq_spec_3 Sum.instDecidableLiftRel.match_1 Sum.instDecidableRelSumLex.match_1 Sum.isLeft.match_1)
end Omega
namespace Omega.Sum
export _root_.Sum (Lex LiftRel elim elim_inl elim_inr getLeft getLeft? getLeft?_inl getLeft?_inr getLeft_inl getRight getRight? getRight?_inl getRight?_inr getRight_inr instBEq instDecidableLiftRel instDecidableRelSumLex instLawfulBEq instReflBEq isLeft isLeft_inl isLeft_inr isRight isRight_inl isRight_inr lex_inl_inl lex_inr_inl lex_inr_inr liftRel_inl_inl liftRel_inr_inr map map_inl map_inr not_liftRel_inl_inr not_liftRel_inr_inl swap swap_inl swap_inr)
end Omega.Sum
namespace Omega.Sum.Lex
export _root_.Sum.Lex (casesOn inl inr rec recOn sep)
end Omega.Sum.Lex
namespace Omega.Sum.LiftRel
export _root_.Sum.LiftRel (casesOn inl inr rec recOn)
end Omega.Sum.LiftRel

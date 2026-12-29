module
public import Init.WF
public import OmegaInit.BinderNameHint
public import OmegaInit.Core
public import OmegaInit.SizeOf

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Acc InvImage.accAux InvImage.accessible InvImage.wf Nat.caseStrongRecOn.match_1 PSigma.lex.match_1 Prod.Lex.instDecidableRelOfDecidableEq.match_1 Prod.Lex.instDecidableRelOfDecidableEq.match_3 Prod.Lex.instDecidableRelOfDecidableEq.match_5 Prod.lex.match_1 Subrelation.accessible Subrelation.wf WellFounded WellFounded.Nat.fix.go WellFounded.Nat.fix.go.congr_simp WellFoundedRelation WellFoundedRelation.mk.noConfusion acc_transGen_iff emptyWf invImage ite_eq_dite measure sizeOfWFRel wfParam)
end Omega
namespace Omega.Acc
export _root_.Acc (below brecOn casesOn intro inv inv_of_transGen ndrec ndrecOn rec recOn transGen)
end Omega.Acc
namespace Omega.Acc.below
export _root_.Acc.below (casesOn intro rec)
end Omega.Acc.below
namespace Omega.Nat
export _root_.Nat (caseStrongRecOn lt_wfRel strongRecOn)
end Omega.Nat
namespace Omega.PSigma
export _root_.PSigma (Lex RevLex SkipLeft instWellFoundedRelation lex lexAccessible lexNdep lexNdepWf mkSkipLeft revLex revLexAccessible skipLeft)
end Omega.PSigma
namespace Omega.PSigma.Lex
export _root_.PSigma.Lex (casesOn left rec recOn right)
end Omega.PSigma.Lex
namespace Omega.PSigma.RevLex
export _root_.PSigma.RevLex (casesOn left rec recOn right)
end Omega.PSigma.RevLex
namespace Omega.Prod
export _root_.Prod (Lex RProd RProdSubLex instWellFoundedRelation lex lexAccessible lex_def rprod)
end Omega.Prod
namespace Omega.Prod.Lex
export _root_.Prod.Lex (casesOn instDecidableRelOfDecidableEq left rec recOn right right')
end Omega.Prod.Lex
namespace Omega.Prod.RProd
export _root_.Prod.RProd (casesOn intro rec recOn)
end Omega.Prod.RProd
namespace Omega.WellFounded
export _root_.WellFounded (apply casesOn fix fixF fixF_eq fix_eq induction intro rec recOn recursion transGen val_wrap wrap)
end Omega.WellFounded
namespace Omega.WellFounded.Nat
export _root_.WellFounded.Nat (eager eager_eq fix)
end Omega.WellFounded.Nat
namespace Omega.WellFoundedRelation
export _root_.WellFoundedRelation (casesOn ctorIdx mk noConfusion noConfusionType rec recOn rel wf)
end Omega.WellFoundedRelation

module
public import Init.WF
public import OmegaInit.Core
public import OmegaInit.SizeOf

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Acc InvImage.accAux InvImage.accessible InvImage.wf Prod.lex.match_1 Subrelation.accessible Subrelation.wf WellFounded WellFounded.Nat.fix.go WellFoundedRelation invImage measure sizeOfWFRel wfParam)
end Omega
namespace Omega.Acc
export _root_.Acc (casesOn intro inv ndrec ndrecOn rec recOn transGen)
end Omega.Acc
namespace Omega.Nat
export _root_.Nat (lt_wfRel strongRecOn)
end Omega.Nat
namespace Omega.Prod
export _root_.Prod (Lex instWellFoundedRelation lex lexAccessible lex_def)
end Omega.Prod
namespace Omega.Prod.Lex
export _root_.Prod.Lex (casesOn left rec recOn right)
end Omega.Prod.Lex
namespace Omega.WellFounded
export _root_.WellFounded (apply casesOn fix fixF fixF_eq fix_eq induction intro rec recOn recursion transGen val_wrap wrap)
end Omega.WellFounded
namespace Omega.WellFounded.Nat
export _root_.WellFounded.Nat (eager eager_eq fix)
end Omega.WellFounded.Nat
namespace Omega.WellFoundedRelation
export _root_.WellFoundedRelation (casesOn mk rec recOn rel wf)
end Omega.WellFoundedRelation

module
public import Init.Control.Lawful.Basic
public import OmegaInit.Control.Id
public import OmegaInit.Core

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Function.const.eq_1 Id.ext Id.ext_iff Id.instLawfulMonad Id.pure_run Id.run_bind Id.run_map Id.run_pure Id.run_seq Id.run_seqLeft Id.run_seqRight LawfulApplicative LawfulFunctor LawfulMonad bind_assoc bind_map bind_pure bind_pure_comp bind_pure_unit comp_map id_map id_map' map_const map_eq_pure_bind map_pure monadLift_self pure_bind pure_id_seq pure_seq pure_seqRight pure_unit_seqLeft seqLeft_eq seqLeft_pure seqRight_eq seqRight_eq_bind seqRight_pure_unit seq_assoc seq_eq_bind seq_eq_bind_map seq_pure)
end Omega
namespace Omega.Functor
export _root_.Functor (map_map map_unit)
end Omega.Functor
namespace Omega.LawfulApplicative
export _root_.LawfulApplicative (casesOn map_pure mk pure_seq rec recOn seqLeft_eq seqRight_eq seq_assoc seq_pure toLawfulFunctor)
end Omega.LawfulApplicative
namespace Omega.LawfulFunctor
export _root_.LawfulFunctor (casesOn comp_map id_map map_const mk rec recOn)
end Omega.LawfulFunctor
namespace Omega.LawfulMonad
export _root_.LawfulMonad (bind_assoc bind_map bind_pure_comp casesOn map_map map_pure' mk pure_bind rec recOn toLawfulApplicative)
end Omega.LawfulMonad

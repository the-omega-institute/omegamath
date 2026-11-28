module
public import Init.Data.Int.DivMod.Basic
public import OmegaInit.Data.Int.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Int.ediv.match_1 Int.emod.match_1 Int.fdiv.eq_1 Int.fdiv.eq_2 Int.fdiv.eq_3 Int.fdiv.eq_4 Int.fdiv.eq_5 Int.fdiv.eq_6 Int.fdiv.match_1 Int.fmod.match_1 Int.tdiv.match_1)
end Omega
namespace Omega.Int
export _root_.Int (bdiv bmod divExact divExact_eq_ediv ediv emod fdiv fmod instDiv instMod natCast_ediv negSucc_ediv_negSucc negSucc_ediv_ofNat_succ negSucc_emod_negSucc negSucc_emod_ofNat ofNat_ediv_negSucc ofNat_ediv_ofNat ofNat_fdiv ofNat_tdiv tdiv tmod)
end Omega.Int

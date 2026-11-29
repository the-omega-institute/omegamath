module
public import Init.Data.BitVec.Bootstrap
public import OmegaInit.Data.BitVec.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (BitVec.getLsbD.eq_1 BitVec.ofNatLT.congr_simp BitVec.setWidth.eq_1)
end Omega
namespace Omega.BitVec
export _root_.BitVec (cons_msb_setWidth eq_of_getElem_eq eq_of_getLsbD_eq eq_of_toNat_eq getElem_cons getElem_setWidth getElem_setWidth' getLsbD_of_ge ofNat_toNat toNat_append toNat_cast toNat_cons toNat_neg toNat_ofBool toNat_ofNat toNat_ofNatLT toNat_setWidth toNat_setWidth')
end Omega.BitVec

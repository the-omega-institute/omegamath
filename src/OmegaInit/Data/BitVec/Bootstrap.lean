module
public import Init.Data.BitVec.Bootstrap
public import OmegaInit.Data.BitVec.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (BitVec.cons.eq_1 BitVec.getLsbD.eq_1 BitVec.getMsbD.eq_1 BitVec.msb.eq_1 BitVec.neg.eq_1 BitVec.ofNatLT.congr_simp BitVec.setWidth'.congr_simp BitVec.setWidth'.eq_1 BitVec.setWidth.eq_1)
end Omega
namespace Omega.BitVec
export _root_.BitVec (cons_induction cons_msb_setWidth eq_of_getElem_eq eq_of_getElem_eq_iff eq_of_getLsbD_eq eq_of_toNat_eq getElem_cons getElem_setWidth getElem_setWidth' getLsbD_ofFin getLsbD_of_ge ofNatLT_eq_ofNat ofNat_toNat setWidth_neg_of_le testBit_toNat toNat_append toNat_cast toNat_cons toNat_neg toNat_ofBool toNat_ofFin toNat_ofNat toNat_ofNatLT toNat_setWidth toNat_setWidth')
end Omega.BitVec

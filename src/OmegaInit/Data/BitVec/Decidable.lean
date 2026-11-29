module
public import Init.Data.BitVec.Decidable
public import OmegaInit.Data.BitVec.Basic
public import OmegaInit.PropLemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (BitVec.instDecidableForallBitVec.match_1 BitVec.instDecidableForallBitVecZero.match_1)
end Omega
namespace Omega.BitVec
export _root_.BitVec (forall_cons_iff forall_zero_iff instDecidableExistsBitVec instDecidableExistsBitVecSucc instDecidableExistsBitVecZero instDecidableForallBitVec instDecidableForallBitVecSucc instDecidableForallBitVecZero)
end Omega.BitVec

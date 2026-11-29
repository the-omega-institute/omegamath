module
prelude
public import OmegaInit.Data.BitVec.Basic

namespace Omega

@[export omega_test_bitvec_hash]
public def bitVecHash (width value : Nat) : Nat :=
  UInt64.toNat (BitVec.hash (BitVec.ofNat width value))

@[export omega_test_bitvec_string]
public def bitVecString (width value : Nat) : String :=
  @ToString.toString (BitVec width) BitVec.instToString (BitVec.ofNat width value)

end Omega

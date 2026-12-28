module
prelude
import OmegaInit.GrindInstances.Ring.BitVec
import OmegaInit.GrindInstances.Ring.SInt
import OmegaInit.GrindInstances.Ring.UInt

namespace Omega
open _root_.Omega.Lean.Grind

private example (w : Nat) : CommRing (BitVec w) := inferInstance
private example (w : Nat) : IsCharP (BitVec w) (Nat.pow 2 w) := inferInstance

private example : CommRing Int8 := inferInstance
private example : IsCharP Int8 (Nat.pow 2 8) := inferInstance

private example : CommRing Int16 := inferInstance
private example : IsCharP Int16 (Nat.pow 2 16) := inferInstance

private example : CommRing Int32 := inferInstance
private example : IsCharP Int32 (Nat.pow 2 32) := inferInstance

private example : CommRing Int64 := inferInstance
private example : IsCharP Int64 (Nat.pow 2 64) := inferInstance

private example : CommRing ISize := inferInstance
private example : IsCharP ISize (Nat.pow 2 System.Platform.numBits) := inferInstance

private example : CommRing UInt8 := inferInstance
private example : IsCharP UInt8 256 := inferInstance

private example : CommRing UInt16 := inferInstance
private example : IsCharP UInt16 65536 := inferInstance

private example : CommRing UInt32 := inferInstance
private example : IsCharP UInt32 4294967296 := inferInstance

private example : CommRing UInt64 := inferInstance
private example : IsCharP UInt64 18446744073709551616 := inferInstance

private example : CommRing USize := inferInstance
private example : IsCharP USize (Nat.pow 2 System.Platform.numBits) := inferInstance

end Omega

module
prelude
public import OmegaInit.System.Platform

namespace Omega.System.Platform

private def flags (windows osx linux emscripten : Bool) : Nat :=
  Nat.add (Bool.casesOn windows 0 1)
    (Nat.add (Bool.casesOn osx 0 2) (Nat.add (Bool.casesOn linux 0 4) (Bool.casesOn emscripten 0 8)))

@[export omega_checked_platform_flags]
public def observedFlags (u : Unit) : Nat :=
  flags (getIsWindows u) (getIsOSX u) (getIsLinux u) (getIsEmscripten u)

@[export omega_checked_platform_cached_flags]
public def cachedFlags (_ : Unit) : Nat := flags isWindows isOSX isLinux isEmscripten

@[export omega_checked_platform_target]
public def observedTarget (u : Unit) : String := getTarget u

@[export omega_checked_platform_cached_target]
public def cachedTarget (_ : Unit) : String := target

@[export omega_checked_platform_threads]
public def threads (u : Unit) : Nat := (Internal.getHardwareConcurrency u).toBitVec.toFin.val

@[export omega_checked_platform_bits]
public def bits (_ : Unit) : Nat := numBits

end Omega.System.Platform

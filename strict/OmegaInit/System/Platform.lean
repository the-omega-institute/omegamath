/-
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Nat.Div.Basic
public import OmegaInit.SimpLemmas
import OmegaInit.Data.Nat.Basic
import OmegaInit.Data.String.Bootstrap

namespace Omega.System.Platform

/- The opaque bodies supply kernel inhabitants. Compiled callers obtain every value from the target runtime. -/
@[extern "omega_word_System_Platform_getIsWindows"]
public opaque getIsWindows (_ : Unit) : Bool := Bool.false

@[extern "omega_word_System_Platform_getIsOSX"]
public opaque getIsOSX (_ : Unit) : Bool := Bool.false

@[extern "omega_word_System_Platform_getIsLinux"]
public opaque getIsLinux (_ : Unit) : Bool := Bool.false

@[extern "omega_word_System_Platform_getIsEmscripten"]
public opaque getIsEmscripten (_ : Unit) : Bool := Bool.false

@[extern "omega_word_System_Platform_getTarget"]
public opaque getTarget (_ : Unit) : String := String.ofList List.nil

@[extern "omega_word_System_Platform_Internal_getHardwareConcurrency"]
public opaque Internal.getHardwareConcurrency (_ : Unit) : UInt32 :=
  UInt32.ofBitVec (BitVec.ofNat 32 0)

end Omega.System.Platform

port_definition System.Platform.isWindows with_native_code with_pinned_visibility
port_definition System.Platform.isOSX with_native_code with_pinned_visibility
port_definition System.Platform.isLinux with_native_code with_pinned_visibility
port_definition System.Platform.isEmscripten with_native_code with_pinned_visibility
port_definition System.Platform.target with_native_code with_pinned_visibility

namespace Omega.System.Platform

private theorem forWidths (p : Nat → Prop) (on32 : p 32) (on64 : p 64) : p numBits :=
  numBits_eq.elim (fun h => Eq.subst (motive := p) h.symm on32)
    (fun h => Eq.subst (motive := p) h.symm on64)

private theorem prove_numBits_pos : Nat.lt 0 numBits :=
  forWidths (fun n => Nat.lt 0 n) (Nat.le_of_ble_eq_true Omega.rfl) (Nat.le_of_ble_eq_true Omega.rfl)

private theorem prove_le_numBits : Nat.le 32 numBits :=
  forWidths (fun n => Nat.le 32 n) (Nat.le_of_ble_eq_true Omega.rfl) (Nat.le_of_ble_eq_true Omega.rfl)

private theorem prove_numBits_le : Nat.le numBits 64 :=
  forWidths (fun n => Nat.le n 64) (Nat.le_of_ble_eq_true Omega.rfl) (Nat.le_of_ble_eq_true Omega.rfl)

private theorem prove_eight_le_numBits : Nat.le 8 numBits :=
  forWidths (fun n => Nat.le 8 n) (Nat.le_of_ble_eq_true Omega.rfl) (Nat.le_of_ble_eq_true Omega.rfl)

private theorem prove_sixteen_le_numBits : Nat.le 16 numBits :=
  forWidths (fun n => Nat.le 16 n) (Nat.le_of_ble_eq_true Omega.rfl) (Nat.le_of_ble_eq_true Omega.rfl)

end Omega.System.Platform

port_proof System.Platform.numBits_pos using Omega.System.Platform.prove_numBits_pos
port_proof System.Platform.le_numBits using Omega.System.Platform.prove_le_numBits
port_proof System.Platform.numBits_le using Omega.System.Platform.prove_numBits_le
port_proof System.Platform.eight_le_numBits using Omega.System.Platform.prove_eight_le_numBits
port_proof System.Platform.sixteen_le_numBits using Omega.System.Platform.prove_sixteen_le_numBits
port_proof System.Platform.eight_dvd_numBits by_constructive_casts
port_proof System.Platform.System.Platform.sixteen_dvd_numBits by_constructive_casts
port_proof System.Platform.System.Platform.dvd_numBits by_constructive_casts
port_proof System.Platform.System.Platform.numBits_dvd by_constructive_casts
port_proof System.Platform.instNeZeroNatNumBits by_constructive_casts
attribute [instance] Omega.System.Platform.instNeZeroNatNumBits

/- The nine official _simp_1 helpers preprocess these propositions to equalities with
True using propext. Their original inequality and divisibility statements are proved above. -/

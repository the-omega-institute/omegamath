/-
Copyright (c) 2025 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module
prelude
public import OmegaInit.Prelude

port_native_records LawfulMonadLift, LawfulMonadLiftT

public section
namespace Omega
export LawfulMonadLiftT (monadLift_pure monadLift_bind)
end Omega

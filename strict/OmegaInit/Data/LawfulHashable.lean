/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import OmegaInit.Core

port_native_records LawfulHashable
port_proof hash_eq
port_proof instLawfulHashableOfLawfulBEq
attribute [instance 100] Omega.instLawfulHashableOfLawfulBEq

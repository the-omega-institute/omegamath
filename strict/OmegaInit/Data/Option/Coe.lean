/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.Coe

port_definition optionCoe with_native_code with_pinned_visibility
attribute [instance] Omega.optionCoe

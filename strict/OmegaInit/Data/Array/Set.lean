/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.Tactics

port_definition Array.set._auto_1
port_definition Array.set with_native_code
port_definition Array.setIfInBounds with_native_code
port_equation_metadata Array.setIfInBounds
port_definition Array.set! with_native_code

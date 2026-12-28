/-
Copyright (c) 2024 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Kim Morrison
-/
module

prelude
public import OmegaInit.Data.Range.Polymorphic.RangeIterator
import OmegaInit.Data.Range.Polymorphic.Iterators
import OmegaInit.Data.Range.Polymorphic.Nat
import OmegaInit.Omega

public import OmegaInit.Data.List.Basic

port_definition Array.lex._auto_1
port_alternative_definition Array.lex from OmegaChecks.InitPort.Alternatives.ArrayLex

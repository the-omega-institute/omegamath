/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import OmegaInit.PropLemmas
import OmegaInit.Data.List.BasicAux
public import OmegaInit.Data.String.Basic
public import OmegaInit.Data.Order.Classes
import OmegaInit.Data.List.Lex
import OmegaInit.Data.Char.Lemmas
import OmegaInit.Data.Char.Order
import OmegaInit.Data.Order.Factories
import OmegaInit.Data.Order.Lemmas

port_proof String.not_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.le_refl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.lt_irrefl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.lt_asymm by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof String.le_total from OmegaChecks.InitPort.Alternatives.StringTransforms by_constructive_rules
port_proof String.lt_trans by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof String.le_antisymm from OmegaChecks.InitPort.Alternatives.StringTransforms by_constructive_rules
port_alternative_proof String.le_trans from OmegaChecks.InitPort.Alternatives.StringTransforms by_constructive_rules
port_proof String.ne_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.instIsLinearOrder by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.instLawfulOrderLT by_constructive_rules keeping_private_names with_pinned_visibility

attribute [instance] Omega.String.instIsLinearOrder Omega.String.instLawfulOrderLT

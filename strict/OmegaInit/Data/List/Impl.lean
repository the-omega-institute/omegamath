/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import OmegaInit.Ext
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.Bool
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Option.Lemmas

port_proof List.eraseIdx.eq_1 by_reflexivity exposing_proof
port_proof List.eraseIdx.eq_2 by_reflexivity exposing_proof
port_proof List.eraseIdx.eq_3 by_reflexivity exposing_proof
port_proof List.eraseIdx.eq_def by_constructive_casts
port_proof List.eraseP.eq_1 by_constructive_casts
port_proof List.eraseP.eq_2 by_constructive_casts
port_proof List.eraseP.eq_def by_constructive_casts
port_proof List.find?.eq_1 by_reflexivity exposing_proof
port_proof List.find?.eq_2 by_reflexivity exposing_proof
port_proof List.find?.eq_def by_constructive_casts
port_proof List.findRev?.eq_1 by_reflexivity
port_proof List.findRev?.eq_2 by_reflexivity
port_proof List.findRev?.eq_def by_constructive_casts
port_proof List.findSomeRev?.eq_1 by_reflexivity
port_proof List.findSomeRev?.eq_2 by_reflexivity
port_proof List.findSomeRev?.eq_def by_constructive_casts
port_proof List.insertIdx.eq_1 by_constructive_casts exposing_proof
port_proof List.modify.eq_1 by_constructive_casts exposing_proof
port_proof List.replace.eq_1 by_constructive_casts
port_proof List.replace.eq_2 by_constructive_casts
port_proof List.replace.eq_def by_constructive_casts
port_proof List.take.eq_1 by_reflexivity exposing_proof
port_proof List.take.eq_2 by_reflexivity exposing_proof
port_proof List.take.eq_3 by_reflexivity exposing_proof
port_proof List.take.eq_def by_constructive_casts
port_proof List.takeWhile.eq_1 by_constructive_casts exposing_proof
port_proof List.takeWhile.eq_2 by_constructive_casts exposing_proof
port_proof List.takeWhile.eq_def by_constructive_casts
port_proof List.zipIdx.eq_1 by_constructive_casts exposing_proof
port_proof List.zipIdx.eq_2 by_constructive_casts exposing_proof
port_proof List.zipIdx.eq_def by_constructive_casts

port_alternative_proof List.find?_append from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_alternative_proof List.findSome?_append from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_private_declaration List.filter.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.find?_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.findSome?.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.findSome?_singleton by_constructive_rules keeping_private_names with_pinned_visibility

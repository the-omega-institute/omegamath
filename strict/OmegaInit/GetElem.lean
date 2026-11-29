/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.Util
public import OmegaInit.Data.List.Basic
import OmegaInit.Data.Nat.Basic

port_native_records GetElem
port_definition Array.instGetElemNatLtSize

port_definition List.instGetElemNatLtLength
port_definition List.getElem_cons_drop._f
port_proof List.getElem_cons_drop

port_definition decidableGetElem? with_native_code
port_definition outOfBounds with_native_code
attribute [never_extract] Omega.outOfBounds
port_definition GetElem?.match_1 with_native_code
port_definition GetElem?.getElem!._default with_native_code
port_native_records GetElem?
port_definition instGetElem?OfGetElemOfDecidable with_native_code
attribute [instance 100] Omega.instGetElem?OfGetElemOfDecidable
port_proof getElem_congr by_constructive_casts
port_proof getElem_congr_coll by_constructive_casts
port_proof getElem_congr_idx by_constructive_casts

port_private_declaration List.getElem_mem.match_1_1
port_definition List.getElem_mem._f by_constructive_casts
port_proof List.getElem_mem by_constructive_casts

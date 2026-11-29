/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public meta import OmegaInit.Prelude
public meta import OmegaInit.Tactics
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Slice.Operations

port_native_records Std.Slice.Internal.SubarrayData
port_definition Std.Slice.Internal.SubarrayData.noConfusionType
port_definition Std.Slice.Internal.SubarrayData.noConfusion
port_definition Std.Slice.Internal.SubarrayData.mk.noConfusion
port_definition Std.Slice.Internal.SubarrayData.ctorIdx with_native_code
port_definition Std.Slice.Internal.SubarrayData._sizeOf_1 with_pinned_visibility
port_definition Std.Slice.Internal.SubarrayData._sizeOf_inst with_pinned_visibility
attribute [instance] Omega.Std.Slice.Internal.SubarrayData._sizeOf_inst
port_proof Std.Slice.Internal.SubarrayData.mk.sizeOf_spec by_reflexivity

port_definition Subarray with_pinned_visibility
port_definition Subarray.array with_native_code with_pinned_visibility
port_definition Subarray.start with_native_code with_pinned_visibility
port_definition Subarray.stop with_native_code with_pinned_visibility
port_definition Subarray.start_le_stop with_native_code with_pinned_visibility
port_definition Subarray.stop_le_array_size with_native_code with_pinned_visibility
port_proof instSelfSliceSubarrayDataSubarray
attribute [instance] Omega.instSelfSliceSubarrayDataSubarray
port_definition Subarray.instSliceSizeSubarrayData with_native_code with_pinned_visibility
attribute [instance] Omega.Subarray.instSliceSizeSubarrayData
port_proof Subarray.start.eq_1 by_reflexivity
port_proof Subarray.stop.eq_1 by_reflexivity
port_proof Subarray.size_eq by_reflexivity
port_proof Std.Slice.size.eq_1 by_reflexivity

port_proof Std.Slice.Internal.SubarrayData.mk.inj by_constructive_casts
port_proof Std.Slice.Internal.SubarrayData.mk.congr_simp by_constructive_casts

port_proof Subarray.size_le_array_size by_constructive_casts
port_definition Subarray.get with_native_code by_constructive_casts with_pinned_visibility
port_definition Subarray.instGetElemNatLtSizeSubarrayData with_native_code by_constructive_casts with_pinned_visibility
attribute [instance] Omega.Subarray.instGetElemNatLtSizeSubarrayData
port_definition Subarray.getD with_native_code by_constructive_casts with_pinned_visibility
port_definition Subarray.get! with_native_code by_constructive_casts with_pinned_visibility
port_definition Subarray.popFront with_native_code by_constructive_casts with_pinned_visibility
port_definition Subarray.empty with_native_code by_constructive_casts with_pinned_visibility
port_definition Subarray.instEmptyCollection with_native_code by_constructive_casts with_pinned_visibility
attribute [instance] Omega.Subarray.instEmptyCollection
port_definition Subarray.instInhabited with_native_code by_constructive_casts with_pinned_visibility
attribute [instance] Omega.Subarray.instInhabited
port_definition Array.toSubarray with_native_code by_constructive_casts with_pinned_visibility
port_definition Subarray.foldrM with_native_code by_constructive_casts with_pinned_visibility
port_definition Subarray.anyM with_native_code by_constructive_casts with_pinned_visibility
port_definition Subarray.allM with_native_code by_constructive_casts with_pinned_visibility
port_definition Subarray.forM with_native_code by_constructive_casts with_pinned_visibility
port_definition Subarray.forRevM with_native_code by_constructive_casts with_pinned_visibility
port_definition Subarray.foldr with_native_code by_constructive_casts with_pinned_visibility
port_definition Subarray.any with_native_code by_constructive_casts with_pinned_visibility
port_definition Subarray.all with_native_code by_constructive_casts with_pinned_visibility
port_private_declaration Subarray.findSomeRevM?.find.match_1 keeping_private_names
port_private_declaration Subarray.findSomeRevM?.find.match_3 keeping_private_names
port_private_declaration Subarray.findSomeRevM?.find._proof_1
port_private_declaration Subarray.findSomeRevM?.find._proof_2
port_private_declaration Subarray.findSomeRevM?.find._f keeping_private_names
port_structural_code private Subarray.findSomeRevM?.find on_arg 7 keeping_private_names
port_private_declaration Subarray.findSomeRevM?._proof_1
namespace Omega.Subarray

@[irreducible, inline] public def findSomeRevM? {α : Type u} {β : Type v} {m : Type v → Type w}
    [Monad m] (as : Subarray α) (f : α → m (Option β)) : m (Option β) :=
  findSomeRevM?.find as f (Std.Slice.size as) (findSomeRevM?._proof_1 as)

end Omega.Subarray

port_definition Subarray.findRevM? with_native_code with_pinned_visibility
port_definition Subarray.findRev? with_native_code with_pinned_visibility

port_definition Array.«term__[:_]» with_meta_code with_pinned_visibility
port_definition Array.«term__[_:]» with_meta_code with_pinned_visibility
port_definition Array.«term__[_:_]» with_meta_code with_pinned_visibility

port_subarray_syntax

namespace Omega.Std.Slice.Internal.SubarrayData

/- Std.Slice.Internal.SubarrayData.mk.injEq identifies the propositions on the
two sides of this equivalence. The pinned proof uses propositional extensionality. -/
private theorem sameFields {α : Type u} {xs ys : Array α} {a b c d : Nat}
    {hab : Nat.le a b} {hbx : Nat.le b xs.size} {hcd : Nat.le c d} {hdy : Nat.le d ys.size} :
    Iff (Eq (mk xs a b hab hbx) (mk ys c d hcd hdy))
        (And (Eq xs ys) (And (Eq a c) (Eq b d))) :=
  Iff.intro mk.inj (fun h =>
    let lhs := mk xs a b hab hbx
    Eq.rec (motive := fun (ys : Array α) _ =>
      ∀ (c d : Nat), Eq a c → Eq b d →
        ∀ (hcd : Nat.le c d) (hdy : Nat.le d ys.size), Eq lhs (mk ys c d hcd hdy))
      (fun c d hc hd =>
        Eq.rec (motive := fun (c : Nat) _ =>
          ∀ (hcd : Nat.le c d) (hdx : Nat.le d xs.size), Eq lhs (mk xs c d hcd hdx))
          (Eq.rec (motive := fun (d : Nat) _ =>
            ∀ (had : Nat.le a d) (hdx : Nat.le d xs.size), Eq lhs (mk xs a d had hdx))
            (fun _ _ => Omega.rfl) hd) hc)
      h.left c d h.right.left h.right.right hcd hdy)

end Omega.Std.Slice.Internal.SubarrayData

port_private_declaration Array.toSubarray._proof_1 by_constructive_rules keeping_private_names

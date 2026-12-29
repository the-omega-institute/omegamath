/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Andrew Kent, Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Array.Subarray
public import OmegaInit.Data.List.Basic

port_native_records Std.Stream
port_native_records Std.ToStream

namespace Omega.Std
export ToStream (toStream)
end Omega.Std

port_definition Std.Stream.ctorIdx with_native_code with_pinned_visibility
port_definition Std.ToStream.ctorIdx with_native_code with_pinned_visibility
port_definition Std.Stream.noConfusionType with_pinned_visibility
port_definition Std.Stream.noConfusion with_pinned_visibility
port_definition Std.Stream.mk.noConfusion with_pinned_visibility
port_definition Std.ToStream.noConfusionType with_pinned_visibility
port_definition Std.ToStream.noConfusion with_pinned_visibility
port_definition Std.ToStream.mk.noConfusion with_pinned_visibility
port_definition Std.instToStreamList with_native_code with_pinned_visibility
port_definition Std.instStreamList.match_1 with_native_code with_pinned_visibility
port_definition Std.instStreamList with_native_code with_pinned_visibility
port_definition Std.instStreamProd.match_1 with_native_code with_pinned_visibility
port_definition Std.instStreamProd.match_3 with_native_code with_pinned_visibility
port_definition Std.instStreamProd with_native_code with_pinned_visibility
attribute [instance] Omega.Std.instToStreamList Omega.Std.instStreamProd Omega.Std.instStreamList
port_definition Stream with_pinned_visibility
port_definition ToStream with_pinned_visibility
port_definition Stream.next? with_native_code with_pinned_visibility
port_definition ToStream.toStream with_native_code with_pinned_visibility
port_deprecation Stream
port_deprecation ToStream

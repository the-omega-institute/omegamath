/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import OmegaInit.Prelude

port_native_records OfScientific
port_definition OfScientific.noConfusionType
port_definition OfScientific.noConfusion
port_definition OfScientific.mk.noConfusion
port_definition OfScientific.ctorIdx with_native_code

public section
namespace Omega
export _root_ (OfScientific)
end Omega

namespace Omega.OfScientific
export _root_.OfScientific (mk rec recOn casesOn ofScientific)
end Omega.OfScientific

namespace OfScientific
export _root_.Omega.OfScientific (noConfusionType noConfusion ctorIdx)
end OfScientific

namespace OfScientific.mk
export _root_.Omega.OfScientific.mk (noConfusion)
end OfScientific.mk

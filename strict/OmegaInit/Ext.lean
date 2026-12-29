/-
Copyright (c) 2021 Gabriel Ebner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Ebner, Mario Carneiro
-/
module
prelude
public import OmegaInit.Core
public import OmegaInit.Data.Array.Basic

port_private_declaration Prod.ext.match_1 keeping_private_names
port_proof Prod.ext
port_proof Prod.ext_iff

port_private_declaration PProd.ext.match_1 keeping_private_names
port_proof PProd.ext
port_proof PProd.ext_iff

port_private_declaration MProd.ext.match_1 keeping_private_names
port_proof MProd.ext
port_proof MProd.ext_iff

port_private_declaration Sigma.ext.match_1 keeping_private_names
port_proof Sigma.ext
port_proof Sigma.ext_iff

port_private_declaration PSigma.ext.match_1 keeping_private_names
port_proof PSigma.ext
port_proof PSigma.ext_iff

port_private_declaration PLift.ext.match_1 keeping_private_names
port_proof PLift.ext
port_proof PLift.ext_iff

port_private_declaration ULift.ext.match_1 keeping_private_names
port_proof ULift.ext
port_proof ULift.ext_iff

port_private_declaration PULift.ext.match_1 keeping_private_names
port_proof PULift.ext
port_proof PULift.ext_iff

port_proof Array.ext_iff
port_proof Subtype.ext_iff
port_proof Char.ext_iff
port_proof PUnit.ext_iff
port_proof Unit.ext by_reflexivity

public section
namespace PProd
export _root_.Omega.PProd (ext ext_iff)
end PProd
namespace PULift
export _root_.Omega.PULift (ext ext_iff)
end PULift
namespace PUnit
export _root_.Omega.PUnit (ext_iff)
end PUnit
namespace Unit
export _root_.Omega.Unit (ext)
end Unit

port_alternative_proof Thunk.ext from OmegaChecks.InitPort.Alternatives.Logic
port_proof Thunk.ext_iff

port_ext Omega.Prod.ext Omega.PProd.ext Omega.MProd.ext
port_ext Omega.Sigma.ext Omega.PSigma.ext Omega.PLift.ext Omega.ULift.ext Omega.PULift.ext
port_ext Omega.Subtype.ext Omega.Array.ext Omega.Char.ext Omega.PUnit.ext Omega.Thunk.ext

port_grind_ext Omega.Array.ext

namespace Thunk
export _root_.Omega.Thunk (ext ext_iff)
end Thunk

/- The backward direction of propext_iff converts an arbitrary equivalence of propositions
to their equality. Its full pinned type entails propext by InitBoundaries.propextFromPropextIff. -/

/- The reverse direction of funext_iff entails funext, as checked by
InitBoundaries.funextFromFunextIff. The corresponding ext and grind registrations
for funext, and the ext registration for propext, require those declarations. -/

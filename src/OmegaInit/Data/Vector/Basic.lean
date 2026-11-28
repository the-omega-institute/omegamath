module
public import Init.Data.Vector.Basic
public import OmegaInit.Data.Array.Basic

public section
namespace Omega
export _root_ (Vector)
end Omega
namespace Omega.Vector
export _root_.Vector (cast casesOn flatMap flatten get noConfusion noConfusionType replicate instGetElemNatLt mk rec size_toArray toArray toList)
end Omega.Vector

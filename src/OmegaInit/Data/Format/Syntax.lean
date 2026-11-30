module
public import Init.Data.Format.Syntax
public import OmegaInit.Data.ToString.Basic
import OmegaInit.Data.ToString.Name
import OmegaInit.Data.Format.Instances
import OmegaInit.Data.Format.Macro

public section
namespace Omega.Lean.Syntax
export _root_.Lean.Syntax (formatStxAux formatStx instToFormat instToString instToFormatTSyntax instToStringTSyntax)
end Omega.Lean.Syntax

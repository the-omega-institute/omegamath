module
public import Init.Data.Format.Syntax
public import OmegaInit.Data.ToString.Basic
import OmegaInit.Data.ToString.Name
import OmegaInit.Data.Format.Instances
import OmegaInit.Data.Format.Macro

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Syntax
export _root_.Lean.Syntax (formatStx formatStxAux instToFormat instToFormatTSyntax instToString instToStringTSyntax)
end Omega.Lean.Syntax

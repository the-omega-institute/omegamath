module
public import Init.Data.Fin.Package
public import OmegaInit.Data.Fin.MinMax
public import OmegaInit.Data.Order.PackageFactories

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Fin
export _root_.Fin (compare_val instLinearOrderPackage)
end Omega.Fin

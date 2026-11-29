module
public import Init.Dynamic
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Dynamic Dynamic.get? Dynamic.mk Dynamic.typeName TypeName TypeNameData instNonemptyDynamic instNonemptyTypeName)
end Omega
namespace Omega.TypeName
export _root_.TypeName (casesOn ctorIdx mk noConfusion noConfusionType rec recOn typeName)
end Omega.TypeName

module
public import Init.System.FilePath
public import OmegaInit.Data.ToString.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (System.FilePath.mk.inj System.FilePath.mk.noConfusion System.FilePath.mk.sizeOf_spec System.SearchPath.parse System.SearchPath.separator System.SearchPath.toString System.instDecidableEqFilePath.decEq System.instHashableFilePath.hash System.instInhabitedFilePath.default)
end Omega
namespace Omega.System
export _root_.System (FilePath SearchPath instCoeStringFilePath instDecidableEqFilePath instHashableFilePath instInhabitedFilePath instReprFilePath instToStringFilePath mkFilePath)
end Omega.System
namespace Omega.System.FilePath
export _root_.System.FilePath (addExtension casesOn components ctorIdx exeExtension extSeparator extension fileName fileStem instDiv instHDivString isAbsolute isRelative join mk noConfusion noConfusionType normalize parent pathSeparator pathSeparators rec recOn toString withExtension withFileName)
end Omega.System.FilePath

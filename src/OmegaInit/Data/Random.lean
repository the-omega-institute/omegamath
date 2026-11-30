module
public import Init.Data.Random
public import OmegaInit.System.IO

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (IO.rand IO.setRandSeed IO.stdGenRef RandomGen RandomGen.mk.noConfusion StdGen StdGen.mk.inj StdGen.mk.noConfusion StdGen.mk.sizeOf_spec instInhabitedStdGen instRandomGenStdGen instReprStdGen instReprStdGen.match_1 mkStdGen randBool randNat stdNext stdRange stdSplit)
end Omega
namespace Omega.RandomGen
export _root_.RandomGen (casesOn ctorIdx mk next noConfusion noConfusionType range rec recOn split)
end Omega.RandomGen
namespace Omega.StdGen
export _root_.StdGen (casesOn ctorIdx mk noConfusion noConfusionType rec recOn s1 s2)
end Omega.StdGen

module
public import Init.Data.Stream
public import OmegaInit.Data.Array.Subarray
public import OmegaInit.Data.List.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Stream.mk.noConfusion Std.ToStream.mk.noConfusion Std.instStreamList.match_1 Std.instStreamProd.match_1 Std.instStreamProd.match_3 Stream Stream.next? ToStream ToStream.toStream)
end Omega
namespace Omega.Std
export _root_.Std (Stream ToStream instStreamList instStreamProd instToStreamList toStream)
end Omega.Std
namespace Omega.Std.Stream
export _root_.Std.Stream (casesOn ctorIdx mk next? noConfusion noConfusionType rec recOn)
end Omega.Std.Stream
namespace Omega.Std.ToStream
export _root_.Std.ToStream (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toStream)
end Omega.Std.ToStream

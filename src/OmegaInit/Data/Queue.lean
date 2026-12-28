module
public import Init.Data.Queue
public import OmegaInit.Data.List.Control

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Queue.mk.inj Std.Queue.mk.noConfusion Std.Queue.mk.sizeOf_spec)
end Omega
namespace Omega.Std
export _root_.Std (Queue)
end Omega.Std
namespace Omega.Std.Queue
export _root_.Std.Queue (casesOn ctorIdx dList dequeue? eList empty enqueue enqueueAll filterM instEmptyCollection instInhabited isEmpty mk noConfusion noConfusionType rec recOn toArray)
end Omega.Std.Queue

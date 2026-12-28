module
public import Init.Data.Range.Polymorphic.RangeIterator
public import OmegaInit.Data.Iterators.Consumers.Monadic.Access
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
public import OmegaInit.Data.Range.Polymorphic.PRange

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (InvImage.eq_1 Nat.lt_wfRel.eq_1 Std.Iter.step.eq_1 Std.Iter.toIterM.eq_1 Std.IterM.DefaultConsumers.forIn'.wf.eq_1 Std.IterM.IsPlausibleSkipSuccessorOf.eq_1 Std.IterM.Step.toPure.eq_1 Std.IterM.step.eq_1 Std.IteratorLoop.rel.eq_1 Std.Rxc.Iterator.instIteratorAccess.match_1 Std.Rxc.Iterator.instIteratorLoop.loop Std.Rxc.Iterator.instIteratorLoop.loop.congr_simp Std.Rxc.Iterator.instIteratorLoop.loop.match_1 Std.Rxc.Iterator.instIteratorLoop.loop.match_3 Std.Rxc.Iterator.instIteratorLoop.match_1 Std.Rxc.Iterator.mk.inj Std.Rxc.Iterator.mk.noConfusion Std.Rxc.Iterator.mk.sizeOf_spec Std.Rxc.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE.eq_1 Std.Rxi.Iterator.instIteratorLoop.match_1 Std.Rxi.Iterator.mk.inj Std.Rxi.Iterator.mk.noConfusion Std.Rxi.Iterator.mk.sizeOf_spec Std.Rxi.instIteratorIteratorIdOfUpwardEnumerable.eq_1 Std.Rxo.Iterator.instIteratorLoop.match_1 Std.Rxo.Iterator.mk.inj Std.Rxo.Iterator.mk.noConfusion Std.Rxo.Iterator.mk.sizeOf_spec Std.Rxo.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT.eq_1)
end Omega
namespace Omega.Std.Rxc
export _root_.Std.Rxc (Iterator instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE)
end Omega.Std.Rxc
namespace Omega.Std.Rxc.Iterator
export _root_.Std.Rxc.Iterator (casesOn ctorIdx instFinite instIteratorAccess instIteratorLoop instLawfulDeterministicIterator instProductive isPlausibleIndirectOutput_iff isPlausibleOutput_iff isPlausibleOutput_next isPlausibleStep_iff isPlausibleSuccessorOf_iff isSome_next_of_isPlausibleIndirectOutput mk next noConfusion noConfusionType rec recOn step step_eq_monadicStep step_eq_step upperBound)
end Omega.Std.Rxc.Iterator
namespace Omega.Std.Rxc.Iterator.Monadic
export _root_.Std.Rxc.Iterator.Monadic (isPlausibleIndirectOutput_iff isPlausibleOutput_iff isPlausibleOutput_next isPlausibleStep_iff isPlausibleSuccessorOf_iff step step_eq_step)
end Omega.Std.Rxc.Iterator.Monadic
namespace Omega.Std.Rxi
export _root_.Std.Rxi (Iterator instIteratorIteratorIdOfUpwardEnumerable)
end Omega.Std.Rxi
namespace Omega.Std.Rxi.Iterator
export _root_.Std.Rxi.Iterator (casesOn ctorIdx instFinite instIteratorAccess instLawfulDeterministicIterator instProductive isPlausibleIndirectOutput_iff isPlausibleOutput_iff isPlausibleOutput_next isPlausibleStep_iff isPlausibleSuccessorOf_iff isSome_next_of_isPlausibleIndirectOutput mk next noConfusion noConfusionType rec recOn step step_eq_monadicStep step_eq_step)
end Omega.Std.Rxi.Iterator
namespace Omega.Std.Rxi.Iterator.Monadic
export _root_.Std.Rxi.Iterator.Monadic (isPlausibleIndirectOutput_iff isPlausibleOutput_iff isPlausibleOutput_next isPlausibleStep_iff isPlausibleSuccessorOf_iff step step_eq_step)
end Omega.Std.Rxi.Iterator.Monadic
namespace Omega.Std.Rxo
export _root_.Std.Rxo (Iterator instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT)
end Omega.Std.Rxo
namespace Omega.Std.Rxo.Iterator
export _root_.Std.Rxo.Iterator (casesOn ctorIdx instFinite instIteratorAccess instIteratorLoop instLawfulDeterministicIterator instProductive isPlausibleIndirectOutput_iff isPlausibleOutput_iff isPlausibleOutput_next isPlausibleStep_iff isPlausibleSuccessorOf_iff isSome_next_of_isPlausibleIndirectOutput mk next noConfusion noConfusionType rec recOn step step_eq_monadicStep step_eq_step upperBound)
end Omega.Std.Rxo.Iterator
namespace Omega.Std.Rxo.Iterator.Monadic
export _root_.Std.Rxo.Iterator.Monadic (isPlausibleIndirectOutput_iff isPlausibleOutput_iff isPlausibleOutput_next isPlausibleStep_iff isPlausibleSuccessorOf_iff step step_eq_step)
end Omega.Std.Rxo.Iterator.Monadic

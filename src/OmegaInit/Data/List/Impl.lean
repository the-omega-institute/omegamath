module
public import Init.Data.List.Impl
public import OmegaInit.Ext

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.eraseIdx.eq_1 List.eraseIdx.eq_2 List.eraseIdx.eq_3 List.eraseIdx.eq_def List.eraseP.eq_1 List.eraseP.eq_2 List.eraseP.eq_def List.find?.eq_1 List.find?.eq_2 List.find?.eq_def List.findRev?.eq_1 List.findRev?.eq_2 List.findRev?.eq_def List.findSomeRev?.eq_1 List.findSomeRev?.eq_2 List.findSomeRev?.eq_def List.insertIdx.eq_1 List.modify.eq_1 List.replace.eq_1 List.replace.eq_2 List.replace.eq_def List.take.eq_1 List.take.eq_2 List.take.eq_3 List.take.eq_def List.takeWhile.eq_1 List.takeWhile.eq_2 List.takeWhile.eq_def List.zipIdx.eq_1 List.zipIdx.eq_2 List.zipIdx.eq_def)
end Omega
namespace Omega.List
export _root_.List (find?_append find?_singleton findSome?_append findSome?_singleton)
end Omega.List

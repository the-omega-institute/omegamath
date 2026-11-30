module
public import Init.Data.List.Basic
public import OmegaInit.Core
public import OmegaInit.Data.List.Notation
public import OmegaInit.Prelude
public import OmegaInit.SimpLemmas
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.any.match_1 List.countP.go List.decidableBAll.match_1 List.decidableBAll.match_3 List.decidableBAll.match_5 List.decidableBEx.match_1 List.decidableBEx.match_3 List.decidableBEx.match_5 List.decidableBEx.match_7 List.decidableLex.match_1 List.decidableLex.match_11 List.decidableLex.match_13 List.decidableLex.match_3 List.decidableLex.match_5 List.decidableLex.match_7 List.decidableLex.match_9 List.dropLast.eq_3 List.dropLast.eq_def List.dropLast.match_1 List.eraseIdx.match_1 List.filter.eq_2 List.filter.match_1 List.filterMap.match_1 List.findFinIdx?.go List.findFinIdx?.go.match_1 List.findIdx.go List.findIdx.go.match_1 List.findIdx?.go List.findSome?.match_1 List.flatMap.eq_1 List.getLast.match_1 List.getLast?.match_1 List.getLastD.match_1 List.head.congr_simp List.head.match_1 List.intersperse.eq_def List.isEqv.match_1 List.isPrefixOf.match_1 List.length.eq_1 List.length.eq_2 List.lex.match_1 List.lookup.match_1 List.map.eq_2 List.modifyHead.eq_1 List.modifyHead.eq_2 List.modifyTailIdx.go List.range'.match_1 List.range.loop List.range.loop.match_1 List.replace.match_1 List.replicate.eq_2 List.replicate.match_1 List.reverseAux.match_1 List.splitAt.go List.splitAt.go.match_1 List.take.match_1 List.unzip.match_1 List.unzip.match_3 List.zip.eq_1 List.zipWith.match_1 List.zipWithAll.match_1)
end Omega
namespace Omega.List
export _root_.List (IsInfix IsPrefix IsSuffix Lex Mem Nodup Pairwise Perm Sublist Subset all all_cons all_nil any any_cons any_nil appendTR append_assoc append_cons append_eq append_nil concat_eq_append cons_append cons_lex_cons cons_lex_nil contains count countP decidableBAll decidableBEx decidableLT decidableLex drop dropLast dropLast_cons_cons dropLast_nil dropLast_singleton drop_eq_nil_of_le drop_nil drop_succ_cons drop_zero elem elem_eq_true_of_mem erase eraseIdx eraseIdx_cons_succ eraseIdx_cons_zero eraseIdx_nil eraseP erase_cons extract filter filterMap filterMap_cons filterMap_nil filter_nil finIdxOf? find? find?_cons find?_nil findFinIdx? findIdx findIdx? findIdx_nil findRev? findSome? findSome?_cons findSome?_nil findSomeRev? flatMap_append flatMap_cons flatMap_nil flatten_cons flatten_nil foldl_cons foldl_nil foldr foldr_cons foldr_nil getLast getLast? head head? head?_cons head?_nil headD headD_cons headD_nil idxOf idxOf? idxOf_nil insert insertIdx instAppend instBEq instDecidableMemOfLawfulBEq instHasSubset instLE instLT instLawfulBEq instMembership instReflBEq intercalate intersperse isEmpty isEmpty_cons isEmpty_nil isEqv isInfixOf_internal isPrefixOf le leftpad length_add_eq_lengthTRAux length_append length_concat length_cons length_dropLast_cons length_nil length_replicate length_set length_singleton lex lex_nil lookup lookup_cons lookup_nil lt map_cons map_nil max max? mem_append_left mem_append_right mem_of_elem_eq_true min min? modify modifyHead modifyHead_cons modifyHead_nil modifyTailIdx nil_append nil_lex_nil nil_zipWithAll of_concat_eq_concat pairwise_cons prod prod_cons prod_eq_foldr prod_nil range range' range'_one range'_succ range'_zero replace replace_cons replicate replicate_succ replicate_zero reverse reverseAux reverseAux_cons reverseAux_eq_append reverseAux_nil reverseAux_reverseAux reverse_cons reverse_nil rightpad singleton splitAt sum sum_cons sum_nil tail tail? tail?_cons tail?_nil tailD tailD_cons tailD_nil tail_cons tail_nil take takeWhile take_nil take_succ_cons take_zero unzip zip zipIdx zipIdx_cons zipWith zipWithAll zipWithAll_cons_cons zipWithAll_nil zipWith_nil_left zipWith_nil_right zip_nil_right)
end Omega.List
namespace Omega.List.Lex
export _root_.List.Lex (casesOn cons nil rec recOn rel)
end Omega.List.Lex
namespace Omega.List.Mem
export _root_.List.Mem (below brecOn casesOn head rec recOn tail)
end Omega.List.Mem
namespace Omega.List.Mem.below
export _root_.List.Mem.below (casesOn head rec tail)
end Omega.List.Mem.below
namespace Omega.List.Pairwise
export _root_.List.Pairwise (below brecOn casesOn cons nil rec recOn)
end Omega.List.Pairwise
namespace Omega.List.Pairwise.below
export _root_.List.Pairwise.below (casesOn cons nil rec)
end Omega.List.Pairwise.below
namespace Omega.List.Perm
export _root_.List.Perm (casesOn cons nil rec recOn swap trans)
end Omega.List.Perm
namespace Omega.List.Sublist
export _root_.List.Sublist (below brecOn casesOn cons cons_cons rec recOn slnil)
end Omega.List.Sublist
namespace Omega.List.Sublist.below
export _root_.List.Sublist.below (casesOn cons cons_cons rec slnil)
end Omega.List.Sublist.below

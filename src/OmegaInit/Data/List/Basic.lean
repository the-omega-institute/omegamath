module
public import Init.Data.List.Basic
public import OmegaInit.Core
public import OmegaInit.Data.List.Notation
public import OmegaInit.Data.Zero
public import OmegaInit.Prelude
public import OmegaInit.SimpLemmas
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.any.match_1 List.append.eq_1 List.append.eq_2 List.append.eq_def List.beq.eq_1 List.beq.eq_2 List.beq.eq_3 List.beq.eq_4 List.beq.eq_def List.concat.eq_1 List.concat.eq_2 List.concat.eq_def List.countP.go List.decidableBAll.match_1 List.decidableBAll.match_3 List.decidableBAll.match_5 List.decidableBEx.match_1 List.decidableBEx.match_3 List.decidableBEx.match_5 List.decidableBEx.match_7 List.decidableLex.match_1 List.decidableLex.match_11 List.decidableLex.match_13 List.decidableLex.match_3 List.decidableLex.match_5 List.decidableLex.match_7 List.decidableLex.match_9 List.dropLast.eq_1 List.dropLast.eq_2 List.dropLast.eq_3 List.dropLast.eq_def List.dropLast.match_1 List.elem.eq_1 List.elem.eq_2 List.elem.eq_def List.erase.eq_1 List.erase.eq_2 List.erase.eq_def List.eraseDupsBy.loop List.eraseIdx.match_1 List.eraseRepsBy.loop List.eraseRepsBy.loop.match_1 List.filter.eq_1 List.filter.eq_2 List.filter.eq_def List.filter.match_1 List.filterMap.match_1 List.filterTR.loop List.filterTR.loop.eq_1 List.filterTR.loop.eq_2 List.filterTR.loop.eq_def List.findFinIdx?.go List.findFinIdx?.go.match_1 List.findIdx.go List.findIdx.go.match_1 List.findIdx?.go List.findSome?.match_1 List.flatMap.eq_1 List.getLast.match_1 List.getLast?.match_1 List.getLastD.match_1 List.head.congr_simp List.head.match_1 List.instDecidablePairwise.match_1 List.instDecidablePairwise.match_3 List.instDecidablePairwise.match_5 List.intersperse.eq_1 List.intersperse.eq_2 List.intersperse.eq_3 List.intersperse.eq_def List.intersperseTR.eq_1 List.intersperseTR.eq_2 List.intersperseTR.eq_3 List.intersperseTR.match_1 List.isEqv.match_1 List.isPrefixOf.eq_1 List.isPrefixOf.eq_2 List.isPrefixOf.eq_3 List.isPrefixOf.eq_def List.isPrefixOf.match_1 List.isSublist.match_1 List.isSuffixOf.eq_1 List.leftpad.eq_1 List.length.eq_1 List.length.eq_2 List.length.eq_def List.lengthTRAux.eq_1 List.lengthTRAux.eq_2 List.lengthTRAux.eq_def List.lex.match_1 List.lookup.match_1 List.map.eq_1 List.map.eq_2 List.map.eq_def List.mapTR.loop List.mapTR.loop.eq_1 List.mapTR.loop.eq_2 List.mapTR.loop.eq_def List.mapTR.loop.match_1 List.modifyHead.eq_1 List.modifyHead.eq_2 List.modifyTailIdx.go List.partition.loop List.partition.loop.match_1 List.range'.match_1 List.range'TR.go List.range'TR.go.eq_1 List.range'TR.go.eq_2 List.range'TR.go.eq_def List.range'TR.go.match_1 List.range.loop List.range.loop.match_1 List.replace.match_1 List.replicate.eq_1 List.replicate.eq_2 List.replicate.eq_def List.replicate.match_1 List.replicateTR.loop List.replicateTR.loop.eq_1 List.replicateTR.loop.eq_2 List.replicateTR.loop.eq_def List.replicateTR.loop.match_1 List.reverse.eq_1 List.reverseAux.eq_1 List.reverseAux.eq_2 List.reverseAux.eq_def List.reverseAux.match_1 List.rightpad.eq_1 List.set.eq_1 List.set.eq_2 List.set.eq_3 List.set.eq_def List.span.loop List.splitAt.go List.splitAt.go.match_1 List.splitBy.loop List.splitBy.loop.match_1 List.take.match_1 List.unzip.match_1 List.unzip.match_3 List.unzipTR.eq_1 List.unzipTR.match_1 List.zip.eq_1 List.zipWith.eq_1 List.zipWith.eq_2 List.zipWith.eq_def List.zipWith.match_1 List.zipWithAll.match_1)
end Omega
namespace Omega.List
export _root_.List (IsInfix IsPrefix IsSuffix Lex Mem Nodup Pairwise Perm Sublist Subset all all_cons all_nil and and_cons and_nil any any_cons any_nil appendTR append_assoc append_cons append_eq append_eq_appendTR append_nil beq_cons_cons beq_cons_nil beq_cons₂ beq_nil_cons beq_nil_nil concat_eq_append cons_append cons_lex_cons cons_lex_nil contains contains_nil count countP decidableBAll decidableBEx decidableLE decidableLT decidableLex drop dropLast dropLast_cons_cons dropLast_cons₂ dropLast_nil dropLast_singleton dropWhile dropWhile_nil drop_eq_nil_of_le drop_nil drop_succ_cons drop_zero elem elem_cons elem_eq_true_of_mem elem_nil empty_eq erase eraseDups eraseDupsBy eraseIdx eraseIdx_cons_succ eraseIdx_cons_zero eraseIdx_nil eraseP eraseReps eraseRepsBy erase_cons erase_nil extract extract_eq_drop_take extract_eq_take_drop filter filterMap filterMap_cons filterMap_nil filterTR filterTR_loop_eq filter_eq_filterTR filter_nil finIdxOf? find? find?_cons find?_nil findFinIdx? findIdx findIdx? findIdx_nil findRev? findSome? findSome?_cons findSome?_nil findSomeRev? flatMap_append flatMap_cons flatMap_nil flatten_cons flatten_nil foldl_cons foldl_nil foldr foldr_cons foldr_nil getLast getLast? getLast?_nil getLastD getLastD_cons getLastD_nil head head? head?_cons head?_nil headD headD_cons headD_nil head_cons idxOf idxOf? idxOf_nil insert insertIdx instAppend instAssociativeHAppend instBEq instDecidableMemOfLawfulBEq instDecidablePairwise instDecidableRelSubsetOfDecidableEq instEmptyCollection instHasSubset instLE instLT instLawfulBEq instLawfulIdentityHAppendNil instMembership instReflBEq intercalate intersperse intersperseTR intersperse_cons_cons intersperse_cons₂ intersperse_nil intersperse_single intersperse_singleton isEmpty isEmpty_cons isEmpty_nil isEqv isEqv_cons_cons isEqv_cons_nil isEqv_cons₂ isEqv_nil_cons isEqv_nil_nil isInfixOf_internal isPerm isPrefixOf isPrefixOf? isPrefixOf_cons_cons isPrefixOf_cons_nil isPrefixOf_cons₂ isPrefixOf_nil_left isSublist isSuffixOf isSuffixOf? isSuffixOf_nil_left le leftpad leftpadTR leftpad_eq_leftpadTR length_add_eq_lengthTRAux length_append length_concat length_cons length_dropLast_cons length_eq_lengthTR length_nil length_replicate length_set length_singleton lex lex_nil lookup lookup_cons lookup_nil lt mapTR mapTR_loop_eq map_cons map_eq_mapTR map_nil max max? mem_append_left mem_append_right mem_of_elem_eq_true min min? modify modifyHead modifyHead_cons modifyHead_nil modifyTailIdx modifyTailIdx_succ_cons modifyTailIdx_succ_nil modifyTailIdx_zero nil_append nil_lex_cons nil_lex_nil nil_removeAll nil_zipWithAll nodupDecidable of_concat_eq_concat or or_cons or_nil pairwise_cons partition prod prod_cons prod_eq_foldr prod_nil range range' range'TR range'_eq_range'TR range'_one range'_succ range'_zero range_zero removeAll replace replace_cons replace_nil replicate replicateTR replicateTR_loop_eq replicateTR_loop_replicate_eq replicate_eq_replicateTR replicate_succ replicate_zero reverse reverseAux reverseAux_cons reverseAux_eq_append reverseAux_nil reverseAux_reverseAux reverse_cons reverse_nil rightpad rotateLeft rotateLeft_nil rotateRight rotateRight_nil singleton span splitAt splitBy sum sum_cons sum_eq_foldr sum_nil tail tail? tail?_cons tail?_nil tailD tailD_cons tailD_nil tail_cons tail_nil take takeWhile takeWhile_nil take_nil take_succ_cons take_zero unzip unzipTR unzip_cons unzip_eq_unzipTR unzip_nil zip zipIdx zipIdx_cons zipIdx_nil zipWith zipWithAll zipWithAll_cons_cons zipWithAll_nil zipWith_cons_cons zipWith_nil_left zipWith_nil_right zip_cons_cons zip_nil_left zip_nil_right «term_<+:_» «term_<+_» «term_<:+:_» «term_<:+_» «term_~_»)
end Omega.List
namespace Omega.List.Lex
export _root_.List.Lex (below brecOn casesOn cons nil rec recOn rel)
end Omega.List.Lex
namespace Omega.List.Lex.below
export _root_.List.Lex.below (casesOn cons nil rec rel)
end Omega.List.Lex.below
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
export _root_.List.Perm (below brecOn casesOn cons nil rec recOn swap trans)
end Omega.List.Perm
namespace Omega.List.Perm.below
export _root_.List.Perm.below (casesOn cons nil rec swap trans)
end Omega.List.Perm.below
namespace Omega.List.Sublist
export _root_.List.Sublist (below brecOn casesOn cons cons_cons cons₂ rec recOn slnil)
end Omega.List.Sublist
namespace Omega.List.Sublist.below
export _root_.List.Sublist.below (casesOn cons cons_cons rec slnil)
end Omega.List.Sublist.below

module
public import Init.Data.List.MapIdx
public import OmegaInit.Data.List.Attach
public import OmegaInit.Data.List.BasicAux
public import OmegaInit.Data.List.OfFn
public import OmegaInit.Data.Option.Attach

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.mapFinIdx.eq_1 List.mapFinIdx.go List.mapFinIdx.go.congr_simp List.mapFinIdx.go.eq_1 List.mapFinIdx.go.eq_2 List.mapFinIdx.go.eq_def List.mapFinIdx.go.match_1 List.mapFinIdxM.go List.mapFinIdx_eq_cons_iff'.match_1 List.mapFinIdx_eq_zipIdx_map.match_1 List.mapIdx.eq_1 List.mapIdx.go List.mapIdx.go.eq_1 List.mapIdx.go.eq_2 List.mapIdx.go.eq_def List.mapIdx.go.match_1 List.mapIdxM.go List.mapIdx_eq_zipIdx_map.match_1)
end Omega
namespace Omega.List
export _root_.List (exists_of_mem_mapFinIdx exists_of_mem_mapIdx getElem?_mapFinIdx getElem?_mapIdx getElem?_mapIdx_go getElem_mapFinIdx getElem_mapFinIdx_go getElem_mapIdx getLast?_mapIdx getLast_mapIdx head?_mapIdx head_mapIdx length_mapFinIdx length_mapFinIdx_go length_mapIdx length_mapIdx_go mapFinIdx mapFinIdxM mapFinIdx_append mapFinIdx_concat mapFinIdx_congr mapFinIdx_cons mapFinIdx_eq_append_iff mapFinIdx_eq_cons_iff mapFinIdx_eq_cons_iff' mapFinIdx_eq_iff mapFinIdx_eq_mapFinIdx_iff mapFinIdx_eq_mapIdx mapFinIdx_eq_nil_iff mapFinIdx_eq_ofFn mapFinIdx_eq_replicate_iff mapFinIdx_eq_singleton_iff mapFinIdx_eq_zipIdx_map mapFinIdx_mapFinIdx mapFinIdx_ne_nil_iff mapFinIdx_nil mapFinIdx_reverse mapFinIdx_singleton mapIdx mapIdxM mapIdx_append mapIdx_concat mapIdx_cons mapIdx_eq_append_iff mapIdx_eq_cons_iff mapIdx_eq_cons_iff' mapIdx_eq_iff mapIdx_eq_mapFinIdx mapIdx_eq_mapIdx_iff mapIdx_eq_nil_iff mapIdx_eq_replicate_iff mapIdx_eq_singleton_iff mapIdx_eq_zipIdx_map mapIdx_go_length mapIdx_mapIdx mapIdx_ne_nil_iff mapIdx_nil mapIdx_reverse mapIdx_set mapIdx_singleton mem_mapFinIdx mem_mapIdx)
end Omega.List

module
public import Init.Data.Array.MapIdx
public import OmegaInit.Data.Array.Attach
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.List.MapIdx

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.mapFinIdx.eq_1 Array.mapFinIdxM.eq_1 Array.mapFinIdxM.map.congr_simp Array.mapFinIdxM.map.eq_1 Array.mapFinIdxM.map.eq_2 Array.mapFinIdxM.map.eq_def Array.mapFinIdx_eq_zipIdx_map.match_1 Array.mapIdx_eq_zipIdx_map.match_1 Array.zipIdx.eq_1 List.mapFinIdxM.eq_1 List.mapFinIdxM.go.congr_simp List.mapFinIdxM.go.eq_1 List.mapFinIdxM.go.eq_2 List.mapFinIdxM.go.eq_def List.mapIdxM.eq_1 List.mapIdxM.go.eq_1 List.mapIdxM.go.eq_2 List.mapIdxM.go.eq_def)
end Omega
namespace Omega.Array
export _root_.Array (back?_mapIdx back_mapIdx exists_of_mem_mapFinIdx exists_of_mem_mapIdx getElem?_mapFinIdx getElem?_mapIdx getElem_mapFinIdx getElem_mapIdx getElem_zipIdx mapFinIdx_append mapFinIdx_congr mapFinIdx_empty mapFinIdx_eq_append_iff mapFinIdx_eq_empty_iff mapFinIdx_eq_iff mapFinIdx_eq_mapFinIdx_iff mapFinIdx_eq_mapIdx mapFinIdx_eq_ofFn mapFinIdx_eq_push_iff mapFinIdx_eq_replicate_iff mapFinIdx_eq_singleton_iff mapFinIdx_eq_zipIdx_map mapFinIdx_induction mapFinIdx_mapFinIdx mapFinIdx_ne_empty_iff mapFinIdx_push mapFinIdx_reverse mapFinIdx_singleton mapFinIdx_spec mapIdx_append mapIdx_empty mapIdx_eq_append_iff mapIdx_eq_empty_iff mapIdx_eq_iff mapIdx_eq_mapFinIdx mapIdx_eq_mapIdx_iff mapIdx_eq_push_iff mapIdx_eq_replicate_iff mapIdx_eq_singleton_iff mapIdx_eq_zipIdx_map mapIdx_induction mapIdx_mapIdx mapIdx_ne_empty_iff mapIdx_push mapIdx_reverse mapIdx_set mapIdx_setIfInBounds mapIdx_singleton mapIdx_spec mem_mapFinIdx mem_mapIdx mem_zipIdx_iff_getElem? mem_zipIdx_iff_le_and_getElem?_sub mk_mem_zipIdx_iff_getElem? mk_mem_zipIdx_iff_le_and_getElem?_sub size_mapFinIdx size_mapIdx size_zipIdx toList_mapFinIdx toList_mapIdx toList_zipIdx zipIdx_toArray)
end Omega.Array
namespace Omega.List
export _root_.List (mapFinIdx_toArray mapIdx_toArray)
end Omega.List

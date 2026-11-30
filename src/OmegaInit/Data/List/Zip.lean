module
public import Init.Data.List.Zip
public import OmegaInit.Data.Function
public import OmegaInit.Ext

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.getElem?_zipWith.match_1 List.getElem?_zipWithAll.match_1 Prod.map.eq_1)
end Omega
namespace Omega.List
export _root_.List (drop_zipWith getElem?_zipWith getElem?_zipWith' getElem?_zipWithAll getElem?_zipWith_eq_some getElem?_zip_eq_some head?_zipWith head?_zipWithAll head_zipWith head_zipWithAll map_fst_zip map_prod_left_eq_zip map_prod_right_eq_zip map_snd_zip map_uncurry_zip_eq_zipWith map_zipWith map_zipWithAll map_zip_eq_zipWith of_mem_zip tail_zip tail_zipWith tail_zipWithAll tail_zip_fst tail_zip_snd take_zipWith unzip_eq_map unzip_fst unzip_replicate unzip_snd unzip_zip unzip_zip_left unzip_zip_right zipWithAll_map zipWithAll_map_left zipWithAll_map_right zipWithAll_replicate zipWith_append zipWith_comm zipWith_comm_of_comm zipWith_eq_append_iff zipWith_eq_cons_iff zipWith_eq_nil_iff zipWith_foldl_eq_zip_foldl zipWith_foldr_eq_zip_foldr zipWith_map zipWith_map_left zipWith_map_right zipWith_replicate' zipWith_self zip_append zip_eq_append_iff zip_eq_cons_iff zip_eq_nil_iff zip_eq_zipWith zip_map zip_map' zip_map_left zip_map_right zip_of_prod zip_replicate' zip_unzip)
end Omega.List

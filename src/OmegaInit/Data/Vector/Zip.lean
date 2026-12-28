module
public import Init.Data.Vector.Zip
public import OmegaInit.Data.Function
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Vector.getElem?_zipWith.match_1)
end Omega
namespace Omega.Vector
export _root_.Vector (extract_zipWith getElem?_zipWith getElem?_zipWith' getElem?_zipWith_eq_some getElem?_zip_eq_some getElem_zip map_fst_zip map_prod_left_eq_zip map_prod_right_eq_zip map_snd_zip map_uncurry_zip_eq_zipWith map_zipWith map_zip_eq_zipWith of_mem_zip reverse_zipWith take_zipWith unzip_eq_map unzip_fst unzip_replicate unzip_snd unzip_zip unzip_zip_left unzip_zip_right zipWith_append zipWith_comm zipWith_comm_of_comm zipWith_eq_append_iff zipWith_foldl_eq_zip_foldl zipWith_foldr_eq_zip_foldr zipWith_map zipWith_map_left zipWith_map_right zipWith_replicate zipWith_self zip_append zip_eq_append_iff zip_eq_zipWith zip_map zip_map' zip_map_left zip_map_right zip_of_prod zip_replicate zip_unzip)
end Omega.Vector

module
prelude
import OmegaInit.Data.List.Int.Prod
namespace Omega

private example (x : Int) (n : Nat) : Eq (List.prod (List.replicate n x)) (HPow.hPow x n) :=
  List.prod_replicate_int

private example (x : Int) : Eq (List.prod (List.replicate 3 x)) (HPow.hPow x 3) :=
  List.prod_replicate_int

private example {xs ys : List Int} : Eq (List.prod (HAppend.hAppend xs ys)) (HMul.hMul xs.prod ys.prod) :=
  List.prod_append_int

private example (xs : List Int) : Eq xs.reverse.prod xs.prod := List.prod_reverse_int xs

end Omega

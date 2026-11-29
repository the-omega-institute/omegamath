module
import all Init.Data.ByteArray.Bootstrap
public import Init.Data.List.Basic

namespace OmegaChecks.InitPort.Alternatives

private theorem byteLoop (xs : List UInt8) (acc : ByteArray) :
    (List.toByteArray.loop xs acc).data.toList = acc.data.toList ++ xs := by
  induction xs generalizing acc with
  | nil => exact (List.append_nil _).symm
  | cons x xs ih =>
    change (List.toByteArray.loop xs (acc.push x)).data.toList = _
    exact (ih (acc.push x)).trans
      ((congrArg (fun ys : List UInt8 => ys ++ xs) List.concat_eq_append).trans
        (List.append_assoc acc.data.toList [x] xs))

public theorem List.toList_data_toByteArray : type_of% @_root_.List.toList_data_toByteArray := by
  intro xs
  exact byteLoop xs ByteArray.empty

end OmegaChecks.InitPort.Alternatives

module
public import Init.Data.Iterators.PostconditionMonad

namespace OmegaChecks.InitPort.Alternatives.Std.Iterators.PostconditionT

public theorem operation_eq_map_mk_operation :
    type_of% @_root_.Std.Iterators.PostconditionT.operation_eq_map_mk_operation := by
  intro α m mon law x
  exact (id_map x.operation).symm

public theorem run_pure : type_of% @_root_.Std.Iterators.PostconditionT.run_pure := by
  intro m mon law α x
  rw [_root_.Std.Iterators.PostconditionT.run_eq_map]
  exact map_pure (f := m) Subtype.val (⟨x, rfl⟩ : {y // x = y})

public theorem run_attachLift : type_of% @_root_.Std.Iterators.PostconditionT.run_attachLift := by
  intro m mon att law α x
  rw [_root_.Std.Iterators.PostconditionT.run_eq_map]
  exact WeaklyLawfulMonadAttach.map_attach (m := m) (x := x)

public theorem ext : type_of% @_root_.Std.Iterators.PostconditionT.ext := by
  intro m mon law α x y hp ho
  cases x with | mk px x =>
  cases y with | mk py y =>
  cases hp
  exact congrArg (_root_.Std.Iterators.PostconditionT.mk px) ((id_map x).symm.trans ho)

public theorem ext_iff : type_of% @_root_.Std.Iterators.PostconditionT.ext_iff := by
  intro m mon law α x y
  constructor
  · rintro rfl
    exact ⟨rfl, id_map _⟩
  · rintro ⟨h, h'⟩
    exact _root_.Std.Iterators.PostconditionT.ext h h'

end OmegaChecks.InitPort.Alternatives.Std.Iterators.PostconditionT

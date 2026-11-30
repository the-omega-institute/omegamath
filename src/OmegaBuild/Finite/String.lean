module
public import Init.Data.String.Iter.Basic
public import Init.Data.String.Iter.Intercalate

namespace OmegaBuild.Finite.String

public abbrev _finiteToStringList {α β : Type} [_root_.Std.Iterator α Id β] [ToString β]
    (it : _root_.Std.Iter (α := α) β) [_root_.Std.Iterators.Finite α Id] : List String :=
  _root_.Std.Iter.toStringList it

public abbrev _finiteToStringArray {α β : Type} [_root_.Std.Iterator α Id β] [ToString β]
    (it : _root_.Std.Iter (α := α) β) [_root_.Std.Iterators.Finite α Id] : Array String :=
  _root_.Std.Iter.toStringArray it

public abbrev _finiteJoinString {α β : Type} [_root_.Std.Iterator α Id β] [ToString β]
    (it : _root_.Std.Iter (α := α) β) [_root_.Std.Iterators.Finite α Id] : String :=
  _root_.Std.Iter.joinString it
public abbrev _finiteIntercalateString {α β : Type} [_root_.Std.Iterator α Id β] [ToString β]
    (s : String.Slice) (it : _root_.Std.Iter (α := α) β)
    [_root_.Std.Iterators.Finite α Id] : String :=
  _root_.Std.Iter.intercalateString s it

end OmegaBuild.Finite.String

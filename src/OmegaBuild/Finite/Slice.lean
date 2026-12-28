module
public import Init.Data.Slice.Operations

namespace OmegaBuild.Finite.Slice

public abbrev _finiteToList {γ : Type u} {α β : Type v}
    [_root_.Std.ToIterator (_root_.Std.Slice γ) Id α β] [_root_.Std.Iterator α Id β]
    (s : _root_.Std.Slice γ) [_root_.Std.Iterators.Finite α Id] : List β :=
  _root_.Std.Slice.toList s
public abbrev _finiteToArray {γ : Type u} {α β : Type v}
    [_root_.Std.ToIterator (_root_.Std.Slice γ) Id α β] [_root_.Std.Iterator α Id β]
    (s : _root_.Std.Slice γ) [_root_.Std.Iterators.Finite α Id] : Array β :=
  _root_.Std.Slice.toArray s
public abbrev _finiteToListRev {γ : Type u} {α β : Type v}
    [_root_.Std.ToIterator (_root_.Std.Slice γ) Id α β] [_root_.Std.Iterator α Id β]
    (s : _root_.Std.Slice γ) [_root_.Std.Iterators.Finite α Id] : List β :=
  _root_.Std.Slice.toListRev s

end OmegaBuild.Finite.Slice

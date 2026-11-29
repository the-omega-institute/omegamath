module
public import Init.ShareCommon

namespace OmegaChecks.InitPort.FactoryModel
open ShareCommon

public abbrev Lookups :=
  (List (Object × Object) → Object → Option Object) × (List Object → Object → Option Object)

/-- The implementation supplied by a builder at exactly the two map and set dictionaries
and initial capacities used by StateFactory.mkImpl. -/
public def implement (b : StateFactoryBuilder) (ptr : BEq Object) (ptrHash : Hashable Object)
    (eq : BEq Object) (hash : Hashable Object) : StateFactoryImpl where
  Map := @b.Map Object Object ptr ptrHash
  Set := @b.Set Object eq hash
  mkState _ := (@b.mkMap Object Object ptr ptrHash 1024, @b.mkSet Object eq hash 1024)
  mapFind? := @b.mapFind? Object Object ptr ptrHash
  mapInsert := @b.mapInsert Object Object ptr ptrHash
  setFind? := @b.setFind? Object eq hash
  setInsert := @b.setInsert Object eq hash

public def mapState (impl : StateFactoryImpl) (past : List (Object × Object)) : impl.Map :=
  past.foldr (fun p m => impl.mapInsert m p.1 p.2) (impl.mkState ()).1

public def setState (impl : StateFactoryImpl) (past : List Object) : impl.Set :=
  past.foldr (fun o s => impl.setInsert s o) (impl.mkState ()).2

public def observe (impl : StateFactoryImpl) : Lookups :=
  (fun past => impl.mapFind? (mapState impl past), fun past => impl.setFind? (setState impl past))

@[expose] public def recover (ops : Lookups) : StateFactoryImpl where
  Map := List (Object × Object)
  Set := List Object
  mkState _ := ([], [])
  mapFind? := ops.1
  mapInsert past k v := (k, v) :: past
  setFind? := ops.2
  setInsert past o := o :: past

public abbrev Package.{u} :=
  (T : Type u) ×' (pack : Lookups → T) ×' (unpack : T → Lookups) ×' (∀ o, unpack (pack o) = o)

public def package.{u} : Package.{u} := ⟨ULift.{u} Lookups, ULift.up, ULift.down, fun _ => rfl⟩

public def pointed (p : Package.{u}) : NonemptyType.{u} :=
  ⟨p.1, ⟨p.2.1 (fun _ _ => none, fun _ _ => none)⟩⟩

/-- Logical bodies of the pinned unsafe pointer operations all return their zero default:
pointer-address equality compares zero with zero, structural object equality returns false. -/
public def write (p : Package.{0}) (b : StateFactoryBuilder) : (pointed p).type :=
  p.2.1 (observe (implement b ⟨fun _ _ => true⟩ ⟨fun _ => 0⟩ ⟨fun _ _ => false⟩ ⟨fun _ => 0⟩))

public def read (p : Package.{0}) (h : (pointed p).type) : StateFactoryImpl := recover (p.2.2.1 h)

public theorem read_write (p : Package.{0}) (b : StateFactoryBuilder) :
    read p (write p b) =
      recover (observe (implement b ⟨fun _ _ => true⟩ ⟨fun _ => 0⟩ ⟨fun _ _ => false⟩ ⟨fun _ => 0⟩)) :=
  congrArg recover (p.2.2.2 _)

end OmegaChecks.InitPort.FactoryModel

namespace OmegaChecks.InitBoundaries.FactoryCarriers
open ShareCommon
open OmegaChecks.InitPort

/-- Fix the map carrier to the supplied pointed type for every key and value type. -/
public def constantMap (M : Type) (empty : M) : StateFactoryBuilder where
  Map _ _ _ _ := M
  mkMap _ := empty
  mapFind? _ _ := none
  mapInsert m _ _ := m
  Set _ _ _ := Unit
  mkSet _ := ()
  setFind? _ _ := none
  setInsert _ _ := ()

private theorem noPredicateInjection {U : Type} (encode : (U → Prop) → U)
    (injective : ∀ p q, encode p = encode q → p = q) : False := by
  let diagonal (x : U) := ∀ p : U → Prop, encode p = x → ¬ p x
  have rejects : ¬ diagonal (encode diagonal) := fun h => h diagonal rfl h
  apply rejects
  intro p eq hp
  exact rejects (injective p diagonal eq ▸ hp)

/-- The total space of map values indexed by small factory references is itself small.
Recovering even an injection for each supplied map carrier would put all its predicates inside it. -/
public theorem noCarrierEmbedding (pack : type_of% @StateFactory.mk) (unpack : type_of% @StateFactory.get)
    (recover : ∀ (M : Type) (empty : M), ∃ encode : M → (unpack (pack (constantMap M empty))).Map,
      ∀ a b, encode a = encode b → a = b) : False := by
  let carrier (factory : StateFactory) := (unpack factory).Map
  let U := Sigma carrier
  let predicate := U → Prop
  let empty : predicate := fun _ => False
  let factory := pack (constantMap predicate empty)
  obtain ⟨encode, injective⟩ := recover predicate empty
  apply noPredicateInjection (fun p : predicate => (⟨factory, encode p⟩ : U))
  intro p q eq
  apply injective
  exact eq_of_heq (Sigma.mk.inj eq).2

private def carrierOf(builder : StateFactoryBuilder) : StateFactoryImpl where
  Map := builder.Map Nat Nat
  Set := Unit
  mkState _ := (@builder.mkMap Nat Nat _ _ 0, ())
  mapFind? _ _ := none
  mapInsert m _ _ := m
  setFind? _ _ := none
  setInsert s _ := s

/-- The lifted carrier equality required by the pinned factory reader would encode every pointed
small type into the fibers of a small family, contradicting the predicate diagonal. -/
public theorem noGetCast (h : ULift.{2} (PLift StateFactory) = ULift.{2} (PLift StateFactoryImpl)) : False := by
  let encode (x : StateFactoryImpl) : StateFactory := (cast h.symm ⟨⟨x⟩⟩).down.down
  let decode (x : StateFactory) : StateFactoryImpl := (cast h ⟨⟨x⟩⟩).down.down
  have inv (x : StateFactoryImpl) : decode (encode x) = x := by
    change (cast h (cast h.symm ⟨⟨x⟩⟩)).down.down = x
    rw [cast_cast]
    rfl
  apply noCarrierEmbedding (fun b => encode (carrierOf b)) decode
  intro M empty
  rw [inv]
  refine ⟨fun (x : M) => x, ?_⟩
  intro a b e
  exact e

/-- A map from represented states to original states preserves all five public operations.
It need only reach states generated by constructors and insertions. -/
public def Simulates (source model : StateFactoryImpl) : Prop :=
  ∃ (map : model.Map → source.Map) (set : model.Set → source.Set),
    (∀ u, map (model.mkState u).1 = (source.mkState u).1 ∧
      set (model.mkState u).2 = (source.mkState u).2) ∧
    (∀ m k, model.mapFind? m k = source.mapFind? (map m) k) ∧
    (∀ m k v, map (model.mapInsert m k v) = source.mapInsert (map m) k v) ∧
    (∀ s o, model.setFind? s o = source.setFind? (set s) o) ∧
    (∀ s o, set (model.setInsert s o) = source.setInsert (set s) o)

/-- All observations through the factory API admit a small handle, even though
recovering every value of each original carrier would contradict the diagonal above. -/
public theorem smallObservableFactory :
    ∃ (Handle : Type) (pack : StateFactoryImpl → Handle) (get : Handle → StateFactoryImpl),
      ∀ source, Simulates source (get (pack source)) := by
  refine ⟨FactoryModel.Lookups, FactoryModel.observe, FactoryModel.recover, fun source => ?_⟩
  exact ⟨FactoryModel.mapState source, FactoryModel.setState source, fun | () => ⟨rfl, rfl⟩,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end OmegaChecks.InitBoundaries.FactoryCarriers

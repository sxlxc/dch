module

public import DCH.Parametric.RegistryProjection
import Mathlib.Tactic

/-! Every charged secondary-store operation on the two comparison heaps
projects to the corresponding operation on the original resident. The
comparison pays even for destroying the auxiliary heap at a rebuild. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Relabel
open Cslib.Algorithms.Lean IntervalTree Columns.Dictionary
open scoped Classical

variable {H : Type} {D : ℕ→ℕ}

def Projects {α β : Type*} (f : α→β) (a : TimeM ℕ β) (b : TimeM ℕ α) :=
  a.ret=f b.ret ∧ a.time≤b.time

def store (e : Key ↪o Key) (s : SecondaryStore.State (H×H)) : SecondaryStore.State H :=
  ⟨s.heap.1,s.members.map e,s.epoch⟩

@[simp] theorem toLex_point (e : Key ↪o Key) (p : Point) : toLex (point e p)=e (toLex p) := rfl

theorem load_projects (hp : VerticalHeap H D) (e : Key ↪o Key) (s : H×H) (ps : List Point) :
    Projects Prod.fst (SecondaryStore.load hp s.1 (ps.map (point e))) (SecondaryStore.load (both hp e) s ps) := by
  induction ps generalizing s with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons p ps ih =>
    obtain ⟨v,t⟩ := ih ((both hp e).insert s p).ret
    refine ⟨v,?_⟩
    change (hp.insert _ _).time+(SecondaryStore.load hp _ _).time+1 ≤
      ((hp.insert _ _).time+(hp.insert _ _).time+1)+(SecondaryStore.load (both hp e) _ _).time+1
    change (SecondaryStore.load hp (hp.insert s.1 (point e p)).ret _).time ≤ _ at t
    omega

theorem insert_projects (hp : VerticalHeap H D) (e : Key ↪o Key) (s : SecondaryStore.State (H×H)) (p : Point) :
    Projects (store e) (SecondaryStore.insert hp (store e s) (point e p)) (SecondaryStore.insert (both hp e) s p) := by
  constructor
  · simp only [SecondaryStore.insert,store,toLex_point,insert_map,both]
  · simp only [SecondaryStore.insert,store,toLex_point,insert_map,both]; omega

theorem put_projects (hp : VerticalHeap H D) (e : Key ↪o Key) (s : SecondaryStore.State (H×H)) (p : Point) :
    Projects (store e) (SecondaryStore.put hp (store e s) (point e p)) (SecondaryStore.put (both hp e) s p) := by
  have ⟨v,t⟩ := insert_projects hp e s p
  simp only [Projects,SecondaryStore.put,show (store e s).members=s.members.map e from rfl,
    toLex_point,lookup_map,Option.isSome_map]
  split <;> simp_all

theorem erase_projects (hp : VerticalHeap H D) (e : Key ↪o Key) (s : SecondaryStore.State (H×H)) (p : Point) :
    Projects (store e) (SecondaryStore.erase hp (store e s) (point e p)) (SecondaryStore.erase (both hp e) s p) := by
  let t := (Columns.Tree.erase (compare (toLex p)) s.members).1
  have ce := collect_map e t []
  simp only [List.map_nil] at ce
  have ⟨v,tm⟩ := load_projects hp e (both hp e).empty (SecondaryStore.collect t []).ret
  simp only [Projects,SecondaryStore.erase,show (store e s).members=s.members.map e from rfl,
    toLex_point,erase_map,show (store e s).epoch=s.epoch from rfl]
  by_cases due : s.epoch.rebuildDue
  · dsimp [t] at ce
    simp only [due,ite_true,ce]
    constructor
    · change SecondaryStore.State.mk _ _ _=SecondaryStore.State.mk _ _ _
      rw [show (SecondaryStore.load hp hp.empty ((SecondaryStore.collect t []).ret.map (point e))).ret=_ from v]
    · change _+_+_+hp.space s.heap.1+3 ≤ _+_+_+(hp.space s.heap.1+hp.space s.heap.2+1)+3
      change (SecondaryStore.load hp hp.empty _).time ≤ _ at tm
      dsimp [t] at tm
      omega
  · simp only [due,ite_false,store,both]; exact ⟨trivial,by omega⟩

end DCH.Parametric.Relabel

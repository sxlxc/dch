module
public import DCH.Unified.Merger.DisjointCoreCreate.Repartition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

namespace Relabel

structure Links where
  incident : Loc → Option ℕ
  shortcut : Loc → Option ℕ

def loc (a : Links) (v : Loc) := {v with incident := a.incident v, shortcut := a.shortcut v}
def cut (a : Links) (c : Cut) := {c with left := loc a c.left, right := loc a c.right}
def data (a : Links) (x : Data) : Data :=
  {x with
    lane := fun b => (x.lane b).map (loc a)
    hull := x.hull.map (loc a)
    cuts := fun b => (x.cuts b).map (cut a)}

variable (a : Links) (x : Data) (b : Bool)

theorem all : (data a x).all = x.all.map (loc a) := by simp [Data.all,data]
theorem addr : ((data a x).lane b).map Loc.addr = (x.lane b).map Loc.addr := by
  rw [data,List.map_map];rfl
theorem cache : ((data a x).lane b).map Loc.cache = (x.lane b).map Loc.cache := by
  rw [data,List.map_map];rfl
theorem node : ((data a x).lane b).map Loc.node = (x.lane b).map Loc.node := by
  rw [data,List.map_map];rfl
theorem point : ((data a x).lane b).map Loc.point = (x.lane b).map Loc.point := by
  rw [data,List.map_map];rfl
theorem cuts : ((data a x).cuts b).map Cut.addr = (x.cuts b).map Cut.addr := by
  rw [data,List.map_map];rfl
theorem ids : ((data a x).cuts b).flatMap Cut.ids = (x.cuts b).flatMap Cut.ids := by
  rw [data,List.flatMap_map];rfl
theorem symbolic : ((data a x).cuts b).map Cut.symbolic = (x.cuts b).map Cut.symbolic := by
  rw [data,List.map_map];rfl
theorem hull : (data a x).hull.map Loc.addr = x.hull.map Loc.addr := by
  rw [data,List.map_map];rfl
theorem visible : (data a x).hull.map Loc.point = x.hull.map Loc.point := by
  rw [data,List.map_map];rfl
theorem header : headerRow (data a x) = headerRow x := by
  simp only [DisjointCore.headerRow,addr,node,cuts,hull];rfl
theorem body : (data a x).bodyIds = x.bodyIds := by
  simp only [Data.bodyIds,Data.ids,Data.all,List.map_append,addr,node,cache,List.flatMap_append,ids];rfl

variable {a x b} {h g : Heap}

structure Edited (x : Data) (a : Links) (h g : Heap) : Prop where
  cell : ∀ v ∈ x.all, ∀ p q r s, h.lookup v.addr = some (locRow v p q r s) →
    g.lookup v.addr = some (locRow (loc a v) p q r s)
  fixed : ∀ i, i ∉ x.all.map Loc.addr → g.lookup i = h.lookup i

theorem apart (p : Assembled x h) :
    (x.all.map Loc.addr).Nodup ∧
    (∀ v ∈ x.all, v.cache ∉ x.all.map Loc.addr ∧ v.node ∉ x.all.map Loc.addr) ∧
    ∀ b, ∀ c ∈ x.cuts b, ∀ i ∈ c.ids, i ∉ x.all.map Loc.addr := by
  have nd := p.unique
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  refine ⟨nd.1.1.1.1,?_,?_⟩
  · intro v m
    exact ⟨fun k => nd.1.1.1.2.2 _ k _ (List.mem_map_of_mem m) rfl,
      fun k => nd.1.1.2.2 _ (List.mem_append_left _ k) _ (List.mem_map_of_mem m) rfl⟩
  intro b c m i hi k
  apply nd.1.2.2 _ (List.mem_append_left _ (List.mem_append_left _ k)) _ _ rfl
  refine List.mem_flatMap.mpr ⟨c,?_,hi⟩
  cases b
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ m

end Relabel
end DCH.Unified.Merger.DisjointCoreCreate

module
public import DCH.Unified.Merger.DisjointCore.OwnerUpdate
public import DCH.Unified.Merger.DisjointCore.IncidentSpace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row)
open scoped Classical

def pinned (r : Row) (u : IncidentRec) := Function.update r 6 (.ptr u.addr)
def cached (v : Loc) := Function.update (cacheRow v) 7 (optPtr v.incident)
def incidentIds (vs : Finset Loc) (tab : IncidentTable) := vs.image fun v => (tab v).addr

/-- The cache keeps the payload search anchor while port six addresses the
index. The original heap records the precise rows to restore on retirement. -/
structure Placement (h g : Heap) (vs : Finset Loc) (tab : IncidentTable) : Prop where
  keys : g.keys = h.keys ∪ incidentIds vs tab
  fresh : ∀ v ∈ vs, (tab v).addr ∉ h
  inj : ∀ v ∈ vs, ∀ w ∈ vs, (tab v).addr = (tab w).addr → v = w
  rows : ∀ v ∈ vs, g.lookup (tab v).addr = some (incidentRow (tab v))
  loc : ∀ v ∈ vs, ∀ r, h.lookup v.addr = some r → g.lookup v.addr = some (pinned r (tab v))
  cache : ∀ v ∈ vs, g.lookup v.cache = some (cached v)
  keep : ∀ i ∈ h, (∀ v ∈ vs, i ≠ v.addr ∧ i ≠ v.cache) → g.lookup i = h.lookup i

variable {x : Data} {root : ℕ} {h g : Heap} {vs : Finset Loc} {tab : IncidentTable}
  {v w : Loc}

theorem Graph.baseRows (a : Graph x root h) (m : v ∈ x.all) :
    h.lookup v.cache = some (cacheRow v) ∧
    ∃ r, h.lookup v.addr = some r ∧ r 2 = .ptr v.cache ∧ r 6 = optPtr v.incident ∧
      r 7 = optPtr v.shortcut := by
  obtain ⟨b,n⟩ : ∃ b, v ∈ x.lane b :=
    (List.mem_append.mp m).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp n
  obtain ⟨_,_,c,_,_,_,lk⟩ := (a.lanes b).cells i hi
  exact ⟨c,_,lk,rfl,rfl,rfl⟩

theorem Graph.separate (a : Graph x root h) (m : v ∈ x.all) (n : w ∈ x.all) :
    v.addr ≠ w.cache ∧ (v ≠ w → v.addr ≠ w.addr ∧ v.cache ≠ w.cache) := by
  have nd := a.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  obtain ⟨l,r,d⟩ := nd.2.1.1.1
  exact ⟨fun e => d _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem n) e,
    fun e => ⟨fun k => e (List.inj_on_of_nodup_map l m n k),
      fun k => e (List.inj_on_of_nodup_map r m n k)⟩⟩

namespace Placement

theorem empty (h : Heap) (tab : IncidentTable) : Placement h h ∅ tab :=
  ⟨by simp [incidentIds],by simp,by simp,by simp,by simp,by simp,by simp⟩

theorem old (a : Placement h g vs tab) {i : ℕ} (m : i ∈ h) : i ∈ g :=
  Finmap.mem_keys.mp (a.keys.symm ▸ Finset.mem_union_left _ (Finmap.mem_keys.mpr m))

theorem size (a : Placement h g vs tab) : g.keys.card = h.keys.card + vs.card := by
  rw [a.keys,Finset.card_union_of_disjoint,incidentIds,Finset.card_image_of_injOn]
  · exact fun v m w n e => a.inj v m w n e
  apply Finset.disjoint_left.mpr
  intro i m n
  obtain ⟨v,k,rfl⟩ := Finset.mem_image.mp n
  exact a.fresh v k (Finmap.mem_keys.mp m)

theorem indexed (a : Placement h g vs tab) (graph : Graph x root h) (m : v ∈ x.all)
    (n : v ∈ vs) : IndexedLoc g v (tab v) := by
  obtain ⟨_,r,lk,_,_,cut⟩ := graph.baseRows m
  exact ⟨⟨_,a.loc v n r lk,rfl,cut⟩,a.rows v n⟩

theorem restore (a : Placement h g ∅ tab) : g = h := by
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ h
  · exact a.keep i m (by simp)
  have out : i ∉ g := by simpa [← Finmap.mem_keys,a.keys,incidentIds] using m
  rw [Finmap.lookup_eq_none.mpr out,Finmap.lookup_eq_none.mpr m]

end Placement
end DCH.Unified.Merger.DisjointCore

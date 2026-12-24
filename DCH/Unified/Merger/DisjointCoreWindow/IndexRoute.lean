module
public import DCH.Unified.Merger.DisjointCoreWindow.IndexDescriptors
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace Scrubbing

def Terminal (h : Heap) (kind : KindAt) (cut : Bool) (w : Word) :=
  w = .nil ∨ ∃ i ∈ h, w = .ptr i ∧ kind i = some cut

structure Trace (h : Heap) (kind : KindAt) (start : Word) (js : List (Fin 10))
    (cut : Bool) (w : Word) : Prop where
  path : Route h kind .nil start js w
  target : Terminal h kind cut w

variable {x : Data} {r i : ℕ} {h g k : Heap} {a tab : IncidentTable} {dead : Finset ℕ}
  {v : Loc} {kind : KindAt} {j : Fin 10} {js : List (Fin 10)} {row : Row} {cut : Bool}
  {w u : Word}

theorem Trace.hop (lk : k.lookup i = some row) (off : kind i = none)
    (step : row j = u) (tail : Trace k kind u js cut w) :
    Trace k kind (.ptr i) (j::js) cut w :=
  ⟨.hop (by simp) off lk (step.symm ▸ tail.path),tail.target⟩

theorem Trace.empty : Trace k kind .nil js cut .nil := ⟨.nil _,.inl rfl⟩

theorem linked_target (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (mv : v ∈ x.all) : Terminal k (tag x tab) true (optPtr v.shortcut) := by
  cases e : v.shortcut with
  | none => exact .inl rfl
  | some i =>
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (live.graph.shortcut v mv i e)
    obtain ⟨_,_,rd⟩ := cut_after live log mc
    exact .inr ⟨_,Finmap.mem_of_lookup_eq_some rd,rfl,by simp [tag,inCuts mc]⟩

def neighboring (x : Data) (v : Loc) :=
  optPtr ((adjacentLoc x true v).bind Loc.shortcut)

theorem from_cache (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (mv : v ∈ x.all) :
    Trace k (tag x tab) (.ptr v.cache) [6,6] false (.ptr (tab v).addr) ∧
    Trace k (tag x tab) (.ptr v.cache) [6,1,7] true (neighboring x v) := by
  have sp : Split g g ∅ := ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩
  have loc (w : Loc) (m : w ∈ x.all) : w.addr ∈ ArchivePath.laneIds x :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m))
  have cache : v.cache ∈ ArchivePath.laneIds x :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mv))
  have rd := (log.lane live cache).trans (live.placed.cache _ (List.mem_toFinset.mpr mv))
  have p := (log.state live).paths _ mv
  obtain ⟨row,lk,eq,_⟩ := p.loc
  constructor
  · apply Trace.hop rd (tag_lane live log cache) (show cached v 6 = .ptr v.addr from rfl)
    apply Trace.hop lk (tag_lane live log (loc v mv)) eq
    exact ⟨.done _,.inr ⟨_,Finmap.mem_of_lookup_eq_some p.record,rfl,tag_incident live log mv⟩⟩
  obtain ⟨d,n⟩ : ∃ d, v ∈ x.lane d :=
    (List.mem_append.mp mv).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
  obtain ⟨_,read,_,_,next⟩ := adjacent_row live sp n true
  apply Trace.hop rd (tag_lane live log cache) (show cached v 6 = .ptr v.addr from rfl)
  apply Trace.hop ((log.lane live (loc v mv)).trans read) (tag_lane live log (loc v mv)) next
  unfold neighboring
  cases e : adjacentLoc x true v with
  | none => exact Trace.empty
  | some u =>
    have m := inAll (adjacent_mem live.graph n (w:=u) (east:=true) e)
    obtain ⟨row,read,_,_,link⟩ := (live.graph.baseRows m).2
    have placed := live.placed.loc _ (List.mem_toFinset.mpr m) _ read
    have current := (log.lane live (loc u m)).trans placed
    exact Trace.hop current (tag_lane live log (loc u m))
      (show pinned row (a u) 7 = optPtr u.shortcut from link) ⟨.done _,linked_target live log m⟩

end Scrubbing

end DCH.Unified.Merger.DisjointCoreWindow

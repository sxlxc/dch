module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphPlacement
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinBridge
import Mathlib.Tactic

/-! Updating only cache pins preserves all tables of the graph after removing overlay fields. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp
open TieBookWrapper (Heap Row Split emptySep)
open DisjointCoreCreate
open SymbolicCreate (HeapSub)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace GraphRows
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}


open SpineCore
variable {tab : IncidentTable} {v : Loc}

structure PinsOnly (x : Data) (h g : Heap) : Prop where
  keys : g.keys = h.keys
  same : ∀ i r, g.lookup i = some r → ∃ s, h.lookup i = some s ∧
    ∀ j : Fin 10, j ≠ 8 → s j = r j
  off : ∀ i, i ∉ x.all.map Loc.cache → g.lookup i = h.lookup i

theorem cache_port (m : i ∈ x.all.map Loc.cache) : port x i 8 := by
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  refine ⟨Phase.lane.patch (laneEntry v),?_,rfl,.inl rfl⟩
  rcases List.mem_append.mp mv with w|e
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem w))
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem e)))

namespace PinsOnly
variable (a : PinsOnly x h g)
include a

theorem read : IndexedHull.Reads g h := by
  intro i j w lk ok
  obtain ⟨r,rd,tag⟩ := lk
  obtain ⟨_,old,agree⟩ := a.same _ _ rd
  exact ⟨_,old,(agree _ (by rcases ok with lo|⟨hi,_⟩ <;> omega)).trans tag⟩

theorem retain (lk : h.lookup i = some r) :
    ∃ s, g.lookup i = some s ∧ rewind x i s = rewind x i r := by
  by_cases mem : i ∈ x.all.map Loc.cache
  · have live := Finmap.mem_of_lookup_eq_some lk
    have now : i ∈ g := by rw [← Finmap.mem_keys,a.keys,Finmap.mem_keys];exact live
    obtain ⟨s,rd⟩ := Finmap.mem_iff.mp now
    obtain ⟨old,same,agree⟩ := a.same _ _ rd
    cases Option.some.inj (lk.symm.trans same)
    refine ⟨_,rd,?_⟩
    funext j
    by_cases eq : j = 8
    · simp [rewind,eq,cache_port mem]
    simp [rewind,agree _ eq]
  exact ⟨_,(a.off _ mem).trans lk,rfl⟩

theorem rebase (ls : List ℕ) (action : ℕ → Row → Row)
    (use : ∀ i r s, rewind x i r = rewind x i s → action i r = action i s) :
    mapped g ls action = mapped h ls action := by
  induction ls with
  | nil => rfl
  | cons i is ih =>
    have eq : action i ((g.lookup i).getD fun _ => .nil) =
        action i ((h.lookup i).getD fun _ => .nil) := by
      cases lk : h.lookup i with
      | none =>
        have off : i ∉ g := by
          rw [← Finmap.mem_keys,a.keys,Finmap.mem_keys]; exact Finmap.lookup_eq_none.mp lk
        rw [Finmap.lookup_eq_none.mpr off]
      | some r =>
        obtain ⟨s,rd,same⟩ := a.retain lk
        rw [rd];exact use _ _ _ same
    change (mapped g is action).insert i _ = (mapped h is action).insert i _
    rw [eq,ih]

theorem body_eq : body x g = body x h := by
  apply a.rebase
  intro i r s same
  simp [stripped,same]

theorem placed_eq : placed x root tab g = placed x root tab h :=
  a.rebase _ _ (fun _ _ _ e => e)

theorem raw (start : Raw x root tab h) : Raw x root tab g := by
  refine ⟨start.nd,a.keys.trans start.cover,?_,?_,?_,?_⟩
  · refine (a.off _ ?_).trans start.header
    intro m
    exact start.head_free (area_body (cache_port m).mem)
  · intro v m
    refine (a.off _ ?_).trans (start.records _ m)
    intro hit
    exact start.table_off m (.tail _ (area_body (cache_port hit).mem))
  · intro v m
    obtain ⟨r,lk,tag⟩ := start.pointer _ m
    exact ⟨_,(a.off _ (fun n => address_off start.unique_body m (cache_port n).mem)).trans lk,tag⟩
  intro v m
  obtain ⟨_,lk,eq⟩ := start.cache _ m
  obtain ⟨_,rd,same⟩ := a.retain lk
  exact ⟨_,rd,same.trans eq⟩

theorem restored {k : Heap} (mask : Mask k g (schedule x)) : Restored x k h :=
  ⟨_,mask,IndexedHull.Reads.atLoc a.read,fun i e _ => a.off i e⟩

end PinsOnly
end GraphRows
end DCH.Unified.Merger.PhysMergerFinal.Finish

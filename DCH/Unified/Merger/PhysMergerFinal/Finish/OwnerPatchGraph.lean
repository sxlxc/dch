module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchService
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinPortFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace OwnerPatch
open GraphRows SpineCore.Init SpineCore.Init.Cross
open TieBookWrapper (Row)
variable {x : Data} {root i : ℕ} {h g k : Heap} {tab : IncidentTable}
  {v : Saved} {dest : Map} {r : Row} {w : SpineBack.Window} {I : Inputs} {G : Finset Point}

def Lands (x : Data) (v : Saved) (dest : Map) :=
  ∀ p, enabled v p → Cross.Owned x (dest p)

structure Rewired (x : Data) (h g : Heap) : Prop where
  keys : g.keys = h.keys
  off : ∀ i, ¬Cross.Owned x i → g.lookup i = h.lookup i
  retain : ∀ {i r}, h.lookup i = some r →
    ∃ s, g.lookup i = some s ∧ rewind x i s = rewind x i r

theorem owner_port (o : Cross.Owned x i) (d : Bool) : GraphRows.port x i (field d) := by
  obtain ⟨o,m,rfl⟩ := o
  obtain ⟨s,n,own⟩ := List.mem_filterMap.mp m
  obtain ⟨b,mem⟩ : ∃ b, s ∈ x.archive b :=
    (List.mem_append.mp n).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  have patch : (⟨o.addr,6,7⟩ : Patch) ∈ (jobs x b .site).map Phase.site.patch :=
    List.mem_map.mpr ⟨siteEntry s,List.mem_map_of_mem mem,by simp [siteEntry,own,Phase.patch]⟩
  refine ⟨⟨o.addr,6,7⟩,?_,rfl,by cases d <;> simp [field]⟩
  cases b <;> simp only [schedule,List.mem_append] <;> tauto

theorem Effect.rewire (a : Effect h g v dest OwnerPatch.keys) (lands : Lands x v dest) :
    Rewired x h g := by
  have inside {i} (event : hit v dest OwnerPatch.keys i) : Cross.Owned x i := by
    obtain ⟨p,_,m,rfl⟩ := event
    exact lands p m
  refine ⟨a.keys,fun i miss => a.off _ (fun e => miss (inside e)),?_⟩
  intro i r lk
  by_cases e : hit v dest OwnerPatch.keys i
  · obtain ⟨s,rd,same⟩ := a.record lk
    refine ⟨_,rd,?_⟩
    funext j
    by_cases l : j = 6
    · have p : GraphRows.port x i 6 := owner_port (inside e) true
      simp [rewind,l,p]
    by_cases u : j = 7
    · have p : GraphRows.port x i 7 := owner_port (inside e) false
      simp [rewind,u,p]
    simp [rewind,same j l u]
  exact ⟨_,(a.off _ e).trans lk,rfl⟩

namespace Rewired
variable (a : Rewired x h g)
include a

theorem rebase (ls : List ℕ) (action : ℕ → Row → Row)
    (use : ∀ i r s, rewind x i r = rewind x i s → action i r = action i s) :
    GraphRows.mapped g ls action = GraphRows.mapped h ls action := by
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
    change (GraphRows.mapped g is action).insert i _ = (GraphRows.mapped h is action).insert i _
    rw [eq,ih]

theorem body_eq : body x g = body x h := by
  apply a.rebase
  intro i r s same
  simp [GraphRows.stripped,same]

theorem placed_eq : placed x root tab g = placed x root tab h :=
  a.rebase _ _ (fun _ _ _ e => e)

theorem raw (start : Raw x root tab h) : Raw x root tab g := by
  refine ⟨start.nd,a.keys.trans start.cover,?_,?_,?_,?_⟩
  · refine (a.off _ ?_).trans start.header
    intro m
    exact start.head_free (area_body (owner_port m true).mem)
  · intro v m
    refine (a.off _ ?_).trans (start.records _ m)
    intro hit
    exact start.table_off m (.tail _ (area_body (owner_port hit true).mem))
  · intro v m
    obtain ⟨r,lk,tag⟩ := start.pointer _ m
    exact ⟨_,(a.off _ (fun n => address_off start.unique_body m (owner_port n true).mem)).trans lk,tag⟩
  intro v m
  obtain ⟨_,lk,eq⟩ := start.cache _ m
  obtain ⟨_,rd,same⟩ := a.retain lk
  exact ⟨_,rd,same.trans eq⟩


end Rewired
end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish

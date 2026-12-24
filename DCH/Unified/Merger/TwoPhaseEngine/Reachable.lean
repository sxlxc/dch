module
public import DCH.Unified.Merger.TwoPhaseEngine.Reverse
public import DCH.Unified.Merger.TwoPhaseEngine.Patch
public import DCH.Unified.Merger.TwoPhaseEngine.ReachablePadding
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}

open ColumnRay Fusion

theorem engineInput_exists (scan : ReachableScan D r I J K G u b flip p xs f s) :
    ∀ᶠ τ in levels, Nonempty (EngineInput τ (ofScan scan)) := by
  filter_upwards [slab_exists scan] with τ h
  obtain ⟨e,_⟩ := h.some.linked_input
  exact ⟨e⟩

private theorem header {h : Heap} {zs : List SiteData} {z : SiteData}
    (rows : WindowQueue.Rows h zs) (mem : z ∈ zs) :
    ∃ p q w, h.lookup z.addr = some (siteRow z p q .nil .nil w) := by
  induction zs with
  | nil => contradiction
  | cons a zs ih =>
    obtain ⟨⟨p,q,rd,_⟩,tail⟩ := rows
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨p,q,_,rd⟩
    exact ih tail m

theorem EngineInput.release (e : EngineInput τ (ofScan scan)) {z : SiteData}
    (m : z ∈ stream true e.rows) :
    let a := e.state.put (port 0) (.ptr z.addr)
    ∃ t, releaseReverse.Runs a t 390 a.size ∧ Hardware.Audited releaseReverse a t 390 a.size ∧
      (∀ i ∈ z.ids, i ∉ t.heap) ∧ ∀ i ∉ z.ids, t.heap.lookup i = e.state.heap.lookup i := by
  intro a
  have mem : z ∈ e.toSlab.sites := (collect e.rows).symm.subset (List.mem_append_right _ m)
  obtain ⟨p,q,w,rd⟩ := header e.queue mem
  obtain ⟨plain,live⟩ := e.live _ mem
  obtain ⟨_,_,_,_,_,_,empty,_⟩ := e.toSlab.reverse_live m
  have zero : saved a (arg 9) = .nil := by
    have keep : saved a = saved e.state := by funext i;simp [reg_saved,a,Store.put,apart]
    rw [keep,e.zero]
  obtain ⟨t,run,audit,_,_,gone,off⟩ := releaseReverse_runs (u:=a) (z:=z)
    (by simp [a,Store.put]) rd zero plain empty ((List.nodup_flatMap.mp e.toSlab.unique).1 z mem)
    live.lo.2.1 live.hi.2.1 (by
      intro l hit
      rcases hit with ml|ml
      · exact (live.lo.2.2 l ml).2.2.1
      exact (live.hi.2.2 l ml).2.2.1)
  exact ⟨t,run,audit,gone,off⟩

theorem deleted_has_reverse (scan : deleted D r u p f s) :
    ∀ᶠ τ in levels, ∀ e : EngineInput τ (ofScan scan), ∃ z, z ∈ stream true e.rows := by
  filter_upwards [padding_alternates (single_delete p) (tail:=[]) rfl] with τ alt
  intro e
  obtain ⟨g,z,edge,gate,top,mem,arc⟩ := alt.witness
  have pos := (forced (A:=painted τ (single p) ∅) e.fr rfl rfl e.old edge gate top mem arc).1
  rw [←e.count] at pos
  exact List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)

/-- Even a reachable scan with a linked, nonempty reversed substream
cannot meet the raw-key postcondition for any memory or budget. -/
theorem reachable_no_build (p : Point) :
    ∃ D r u f s, ∃ scan : deleted D r u p f s,
      (∀ᶠ τ in levels, ∃ e : EngineInput τ (ofScan scan), ∃ z, z ∈ stream true e.rows) ∧
      ∀ initial m, ¬ Built initial scan.patch.rows m := by
  obtain ⟨D,r,u,f,s,scan,_,no⟩ := reachable_padding p
  refine ⟨D,r,u,f,s,scan,?_,?_⟩
  · filter_upwards [engineInput_exists scan,deleted_has_reverse scan] with τ input has
    exact ⟨input.some,has _⟩
  rintro initial m ⟨t,h,q,k,_,_,_,tree,_⟩
  exact no _ _ _ _ _ tree

end DCH.Unified.Merger.TwoPhaseEngine

module
public import DCH.Unified.Merger.TwoPhaseEngine.Ground
public import DCH.Unified.Merger.SpineCore.Access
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
  {scan : StageSource r I J K G b flip p xs f}

open CutList ArchivePath
variable {h k : Heap} {paths : Lists}

theorem prune_trail (c : Chains h paths) (ids : List ℕ) :
    ∃ g, Trail h paths g (prune paths (ids.map Word.ptr)) := by
  induction ids with
  | nil =>
    rw [List.map_nil,show prune paths [] = paths by funext d;simp [prune]]
    exact ⟨_,.start⟩
  | cons i ids ih =>
    obtain ⟨g,log⟩ := ih
    rw [List.map_cons,prune_cons]
    by_cases m : i ∈ both (prune paths (ids.map Word.ptr))
    · obtain ⟨_,_,rm⟩ := (log.chains c).remove m
      exact ⟨_,.cut log m rm⟩
    rw [show delete (prune paths (ids.map Word.ptr)) i = prune paths (ids.map Word.ptr) from
      funext fun d => keep_filter fun n => m (member_iff.mpr ⟨d,n⟩)]
    exact ⟨_,log⟩

def Slab.remaining (a : Slab τ scan) : Lists := fun d => (a.ext d).map SiteData.addr

theorem Slab.remaining_eq (a : Slab τ scan) :
    a.remaining = prune (archives scan.data) (a.ids.map Word.ptr) := by
  funext d
  simp [remaining,ext,prune,archives,List.filter_map,Function.comp_def]

theorem Slab.remaining_off (a : Slab τ scan) {i : ℕ} (m : i ∈ both a.remaining) :
    i ∉ a.ids := by
  obtain ⟨d,n⟩ := member_iff.mp m
  rw [a.remaining_eq] at n
  simpa using (List.mem_filter.mp n).2

theorem oldHeaders (scan : ReachableScan D r I J K G u b flip p xs f s) :
    both (archives scan.data) ⊆ scan.x.both.map SiteData.addr := by
  intro i m
  obtain ⟨d,n⟩ := member_iff.mp m
  obtain ⟨z,hit,rfl⟩ := List.mem_map.mp n
  rw [scan.scan.edit.edit.routed.archives] at hit
  exact List.mem_map_of_mem (both_mem (List.mem_filter.mp hit).1)

theorem Slab.off (a : Slab τ scan) {i : ℕ}
    (m : i ∈ a.footprint) (out : i ∉ a.ids) : i ∉ scan.x.both.map SiteData.addr := by
  obtain ⟨_,g,_⟩ := a.closed
  obtain ⟨z,mz,h⟩ := List.mem_flatMap.mp m
  obtain ⟨n,plain⟩ := a.original mz
  have ct : i ∈ contentKeys z := by
    rcases List.mem_append.mp ((split_keys z).subset h) with key|hit
    · simp [controlKeys,plain] at key
      exact (out (key ▸ List.mem_map_of_mem mz)).elim
    exact hit
  rw [←both_eq]
  exact (content_off g (List.mem_flatMap.mpr ⟨z,n,ct⟩)).2.2

variable {scan : ReachableScan D r I J K G u b flip p xs f s}

theorem Slab.disjoint_headers (a : Slab τ (ofScan scan)) {i : ℕ} (m : i ∈ both a.remaining) :
    i ∉ a.footprint := by
  have h := a.remaining_off m
  obtain ⟨d,n⟩ := member_iff.mp m
  rw [a.remaining_eq] at n
  exact fun hit => a.off hit h (oldHeaders scan (member_iff.mpr ⟨d,(List.mem_filter.mp n).1⟩))

variable {scan : StageSource r I J K G b flip p xs f}

theorem Slab.header_sub (a : Slab τ scan) : a.ids ⊆ scan.x.both.map SiteData.addr :=
  List.map_subset _ fun _ m => (a.original m).1

theorem header_row {x : Data} {i : ℕ} (m : i ∈ x.both.map SiteData.addr) : i ∈ siteRows x := by
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  exact List.mem_flatMap.mpr ⟨z,mz,by simp [unowned,SiteData.ids]⟩

end DCH.Unified.Merger.TwoPhaseEngine

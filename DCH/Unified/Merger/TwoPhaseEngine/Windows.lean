module
public import DCH.Unified.Merger.TwoPhaseEngine.TaggedPadded
public import DCH.Unified.Merger.TwoPhaseEngine.LastCut
public import DCH.Unified.Merger.TwoPhaseEngine.Work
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

open TaggedLane ColumnRay

theorem Exterior.tagged {a : Slab τ (ofScan scan)} {h k : Heap} {t : State}
    (ext : Exterior a h) (sp : Split t.heap k h) (d : Bool) :
    ∃ j, Tagged t.heap (scan.data.lane d) j := by
  obtain ⟨j,path⟩ := (ext.lanes d).2.1
  refine ⟨j,path.move ?_⟩
  intro v m
  obtain ⟨l,r,eq⟩ := List.append_of_mem m
  obtain ⟨_,_,_,_,lk⟩ := TaggedLane.read path eq
  have n := Finmap.mem_of_lookup_eq_some lk
  rw [sp.eq,Finmap.lookup_union_right (fun hit => sp.sep _ hit n)]

theorem UnifiedInput.buildPatch (e : UnifiedInput τ scan) (legal : J.Legal) :
    TaggedBuild.Built (TaggedBuild.start e.state scan.patch.rows scan.patch.post)
      scan.patch.rows := by
  obtain ⟨j,path⟩ := e.outside.tagged e.split b
  exact TaggedBuild.slice_runs legal (e.outside.lanes b).1 path scan.patch.contiguous

/-- The open interval may be empty. The two cursors are tagged node pointers. -/
theorem Exterior.buildOpenColumns {a : Slab τ (ofScan scan)} {h k : Heap} {t : State}
    (ext : Exterior a h) (sp : Split t.heap k h) (legal : J.Legal) (lo hi : ℝ) :
    let L := UpperChain ((painted τ J G).side b).toFinset
    ∃ pre vs post, scan.data.lane b = pre ++ vs ++ post ∧
      vs.map (Loc.eval τ) = L.filter (fun p => decide (p.1 ∈ Set.Ioo lo hi)) ∧
      vs.length = openColumns L lo hi ∧ TaggedBuild.Built (TaggedBuild.start t vs post) vs := by
  obtain ⟨pre,vs,post,eq,view,len⟩ := paddedOpen_slice (a.chains b).order lo hi
  obtain ⟨j,path⟩ := ext.tagged sp b
  exact ⟨pre,vs,post,eq,view,len,TaggedBuild.slice_runs legal (ext.lanes b).1 path eq⟩

theorem UnifiedInput.buildOpenColumns (e : UnifiedInput τ scan) (legal : J.Legal) (lo hi : ℝ) :
    let L := UpperChain ((painted τ J G).side b).toFinset
    ∃ pre vs post, scan.data.lane b = pre ++ vs ++ post ∧
      vs.map (Loc.eval τ) = L.filter (fun p => decide (p.1 ∈ Set.Ioo lo hi)) ∧
      vs.length = openColumns L lo hi ∧
      TaggedBuild.Built (TaggedBuild.start e.state vs post) vs :=
  e.outside.buildOpenColumns e.split legal lo hi

/-- The padded hardware build and release both succeed on the very heap
where the last comparison is outside the domain of either slice test. -/
theorem singleton_patch_run (p : Point) :
    ∃ D r u f s, ∃ scan : deleted D r u p f s, ∀ᶠ τ in levels,
      ∃ e : UnifiedInput τ scan, scan.patch.rows.map key = [0,0] ∧
        e.w.faces.q.point.1 ∈ e.w.faces.part.live.cuts ∧
        (∀ vs ⊆ scan.patch.rows, ¬ Exact.Spans vs τ e.w.faces.q.point) ∧
        let start := TaggedBuild.start e.state scan.patch.rows scan.patch.post
        TaggedBuild.Built start scan.patch.rows ∧
        ∃ t k, TaggedBuild.lifetime.Runs start t k (e.state.size+C_col_space*3) ∧
          Hardware.Audited TaggedBuild.lifetime start t k (e.state.size+C_col_space*3) ∧
          t.heap = e.state.heap ∧ k ≤ (TaggedBuild.rate+1+C_col_free)*3 := by
  obtain ⟨D,r,u,f,s,scan,info⟩ := singleton_uncovered p
  refine ⟨D,r,u,f,s,scan,?_⟩
  filter_upwards [info] with τ witness
  obtain ⟨e,last,missing⟩ := witness
  have built := e.buildPatch (single_delete p).pivot.2.2.2
  refine ⟨e,guard_keys scan,last,missing,built,?_⟩
  have call := built.release
  rw [scan.patch.length] at call
  exact call

end DCH.Unified.Merger.TwoPhaseEngine

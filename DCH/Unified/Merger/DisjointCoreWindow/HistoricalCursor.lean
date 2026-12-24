module
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalWindow
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Geometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.History
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open Overlay Historical DisjointCoreTwoPhase
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {v : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners v}

theorem cursor {zs : List Point} (ordered : zs.Pairwise fun a b => a.1 < b.1) (x : ℝ) :
    Nonempty (Reestablish.Cursor zs x) := by
  induction zs with
  | nil => exact ⟨⟨[],[],rfl,by simp,by simp⟩⟩
  | cons p ps ih =>
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp ordered
    rcases le_or_gt p.1 x with low|high
    · obtain ⟨c⟩ := ih sorted
      refine ⟨⟨c.before ++ [p],c.after,?_,?_,c.upper⟩⟩
      · simp only [List.reverse_append,List.reverse_singleton,List.cons_append,
          List.nil_append,←c.repr]
      intro q h
      rcases List.mem_append.mp h with m|m
      · exact c.lower q m
      rwa [List.mem_singleton.mp m]
    refine ⟨⟨[],p::ps,rfl,by simp,?_⟩⟩
    intro q h
    rcases List.mem_cons.mp h with rfl|m
    · exact high
    exact high.trans (lt _ m)

variable (w : Guarded τ S V T H L ss us v l r own)

theorem Guarded.archiveWindow (space : w.Spacing) :
    ∃ a : ArchiveWindow S V T H L, a.view = v ∧ a.l = l ∧ a.r = r ∧
      a.part.live.bands = w.faces.part.live.bands ∧ a.p = w.faces.p ∧ a.q = w.faces.q := by
  obtain ⟨fringe⟩ := w.fringe_iff.mpr space
  obtain ⟨c⟩ := cursor (upperChain_increasing (discretize T H)) v.old.1
  exact ⟨⟨_,_,_,_,w.pair.archive,w.faces.part,w.pair.back,v,l,r,fringe,w.faces.domains,c⟩,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

end DCH.Unified.Merger.DisjointCoreWindow.History

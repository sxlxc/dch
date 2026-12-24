module
public import DCH.Unified.Merger.DisjointCoreWindow.CutCoverage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
open DCH.JoinDelete.Physical (Directory)

variable {x : Data} {r : ℕ} {h g : Heap} {d : Bool} {I J : Inputs} {t : Params}
  {a : Anchors} {lo hi : Loc} {view : SpliceView} {s : Store R_win 10}

theorem affected_cover (graph : Graph x r h) (pad : TieBookWrapper.Padded I J)
    (cert : Certificate t J x) (chords : Chords x d) (n : DisjointCoreFront.Neighbors x d a lo hi)
    (sel : ∀ j, selected s j ↔ relevant x lo a.pivot hi j)
    (left : view.leftEnd = some (lo.eval t)) (old : view.old = a.pivot.eval t)
    (right : view.rightEnd = some (hi.eval t)) (i : ℕ) :
    Word.ptr i ∈ sitePorts.map (windowBank s).reg ↔
      i ∈ damageSites x d lo a.pivot hi (cutsNear x t J d view) := by
  have exactCuts := Finset.Subset.antisymm (cutsNear_subset graph pad cert chords n left old right)
    (direct_subset graph (cert.directions d) pad.legal chords (anchor_lane n) left old right)
  rw [exactCuts,port_cover graph (anchor_lane n) sel]

theorem SpliceOutput.coverage {D : Directory} {K G : Finset Point} {u u' : Name}
    {cost : ℕ} {p : Point} {xs : List Point} {flip : Bool} {pkt : Word} {f : Heap}
    (out : SpliceOutput D r I K u u' cost d p xs J G flip pkt h f x a lo hi s) (chords : Chords x d) :
    ∃ params A B, TieBookWrapper.Padded A B ∧ Certificate params B x ∧
      ∀ view : SpliceView, view.leftEnd = some (lo.eval params) → view.old = a.pivot.eval params →
      view.rightEnd = some (hi.eval params) →
      let damaged := damageSites x d lo a.pivot hi (cutsNear x params B d view)
      damaged.card ≤ 32 ∧
      (∀ i, Word.ptr i ∈ sitePorts.map (windowBank s).reg ↔ i ∈ damaged) ∧
      (∀ z ∈ x.both, z ∈ extracted s x.both ↔ z.addr ∈ damaged) := by
  obtain ⟨_,_,splice⟩ := out.state
  obtain ⟨_,_,_,_,_,_,_,_,cl,live,_,_,_,_,_,_,params,A,B,pad,cert,_⟩ := splice.state
  obtain ⟨_,_,_,_,_,_,_,prior,_⟩ := cl.state
  obtain ⟨_,_,_,_,ready,_⟩ := prior.history
  refine ⟨params,A,B,pad,cert,fun v l o r => ?_⟩
  have cover := affected_cover live.graph pad cert chords ready.near out.selectedSites l o r
  refine ⟨affected_card live ready.logic (cert.directions d) (anchor_lane ready.near) v,
    cover,fun z m => ?_⟩
  rw [← cover,port_selection]
  simp only [extracted,List.mem_filter,m,decide_eq_true_eq,true_and]

end DCH.Unified.Merger.DisjointCoreWindow

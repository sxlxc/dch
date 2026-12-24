module
public import DCH.Unified.Merger.DisjointCoreWindow.CutOutcome
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open DCH.JoinDelete.Physical (Directory)
open Scrubbing

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {zs : List SiteData}

open TieBookWrapper (winner)
open Filter

theorem makeView {params : Params} {A B : Inputs} {ys : List Point}
    (dir : Direction params A x b)
    (span : ∃ l r, x.lane b = l ++ lo :: a.pivot :: hi :: r)
    (step : PosState.TicketStep A b (a.pivot.eval params) ys B)
    (gone : a.pivot.eval params ∉ ys) :
    ∃ view, TestCase x b a lo hi params A (B.side b).toFinset view ∧ view.fresh = ys := by
  obtain ⟨l,r,e⟩ := span
  let L := l.map (Loc.eval params)
  let R := r.map (Loc.eval params)
  let view : SpliceView := ⟨L,some (lo.eval params),a.pivot.eval params,ys,some (hi.eval params),R⟩
  have old : A.side b = (L ++ [lo.eval params]) ++ a.pivot.eval params :: hi.eval params :: R := by
    rw [← dir.source,e];simp [L,R]
  have inc := (BaseChain.of_canonical (step.legal.side_canonical b)).increasing
  rw [old] at inc
  have absent : a.pivot.eval params ∉ L ++ [lo.eval params] := fun m =>
    ((List.pairwise_append.mp inc).2.2 _ m _ List.mem_cons_self).false
  have before : view.oldList = A.side b := by simp [old,view,SpliceView.oldList]
  have after : view.newList = B.side b := by
    have raw : B.side b = splice (a.pivot.eval params) ys (A.side b) := by
      rw [← step.result];cases b <;> rfl
    rw [raw,old,splice_at _ _ _ _ absent]
    simp [SpliceView.newList,view]
  have legal : B.Legal := step.result ▸ step.edit.result
  obtain ⟨w,ok,_,_,_,fresh⟩ := step.edit.splice_view step.legal gone
  refine ⟨view,⟨dir,?_,rfl,rfl,rfl,?_,?_,by simp [view],by simp [view],?_⟩,rfl⟩
  · simp [e]
  · rw [before];exact BaseChain.of_canonical (step.legal.side_canonical b)
  · rw [after];exact BaseChain.of_canonical (legal.side_canonical b)
  exact fun q m => ok.freshInputs _ (fresh.symm ▸ (show q ∈ ys from m))

theorem splice_geometry
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ∃ view,
      TestCase x b a lo hi τ (painted τ I K) ((painted τ J G).side b).toFinset view ∧
      view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) := by
  obtain ⟨_,_,_,_,_,_,st,_⟩ := out.state
  obtain ⟨_,_,_,_,ready,_⟩ := st.stage.history
  filter_upwards [ready.logic.cert,edit.geometry] with τ cert call
  obtain ⟨step,gone,_⟩ := call
  have point : a.pivot.eval τ = winner τ I K p := by
    rw [Loc.eval,ready.point,winner,Function.comp_apply,Tie.key,edit.pivot.2.1]
    cases b <;> by_cases m : p ∈ K <;> simp [real,TaggedPoint.eval,Tie.mark,m]
  rw [← point] at step gone
  exact makeView (cert.directions b) ready.near.span step gone

end CutList

end DCH.Unified.Merger.DisjointCoreWindow

module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginResidual
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Margin
open ArchivePath SpineCore.Extract
open TieBookWrapper (Row)
open FingerTree24Mut (Step)
variable {x : Data} {h f k g : Heap} {root : ℕ} {l xs r : List ℕ} {s t : ArchivePath.State}

open TwoPhaseEngine

theorem Present.move (rd : Present x root h l xs r)
    (same : ∀ i, i = root ∨ i ∈ both (archives x) → g.lookup i = h.lookup i) :
    Present x root g l xs r := by
  have move {j : Fin 10} {ys : List ℕ} (p : Walk h j ys) (sub : ys ⊆ both (archives x)) :
      Walk g j ys :=
    p.move fun i m _ lk => ⟨_,(same _ (.inr (sub m))).trans lk,rfl⟩
  obtain ⟨old,q,head,w,e⟩ := rd.heads
  refine ⟨⟨⟨fun d => ?_,old.unique⟩,_,(same root (.inl rfl)).trans head,w,e⟩,
    rd.off,⟨move rd.walk.1 rd.sub,move rd.walk.2 (fun _ m => rd.sub (List.mem_reverse.mp m))⟩,
    rd.unique,rd.sub⟩
  have inc : archives x d ⊆ both (archives x) := fun _ m => member_iff.mpr ⟨_,m⟩
  exact ⟨move (old.path d).1 inc,move (old.path d).2 (fun _ m => inc (List.mem_reverse.mp m))⟩

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish

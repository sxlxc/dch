module

public import DCH.Splitter.ProbeDynamicStage
import Mathlib.Tactic

/-! Connect a direct stage to the paper's measured split. A suspension must keep precisely the post-transfer bracket. A hit returns the existing interface's exact SplitAt witness. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

variable {β : Type} {xs : List β} {j : SplitterJoin.Closed xs}
  {c : ProtectedColoring xs.length}

def Agreed (j : SplitterJoin.Closed xs) (q : SplitterJoin.Result)
    (reply : SplitterJoin.Reply xs) :=
  match q.outcome with
  | .suspended => ∃later : SplitterJoin.Closed xs,reply=SplitterJoin.Reply.suspended later ∧
      later.blocks.left.size=q.finger ∧ later.stop=j.stop
  | .found i => SplitterJoin.SplitAt i reply

theorem agreed (hm : j.colors.Shrinks c) :
    let q := SplitterJoin.query c j.blocks.left.size j.stop (j.valid.shrinks hm)
    Agreed j q (j.split c hm).val.reply := by
  let q := SplitterJoin.query c j.blocks.left.size j.stop (j.valid.shrinks hm)
  have hq := SplitterJoin.query_correct (j.valid.shrinks hm)
  have hf : q.finger=j.blocks.left.size+q.transfers := hq.1
  have hb : q.finger≤j.stop := hq.2.1
  have stop := j.stop_ok
  have hok := SplitterJoin.Blocks.advance_ok q.transfers j.blocks (by omega)
  have hl : (j.blocks.advance q.transfers).left.size=q.finger := hok.2.1.trans hf.symm
  unfold SplitterJoin.Closed.split
  dsimp only
  split
  · rename_i i seen
    unfold Agreed
    simp only [seen]
    exact SplitterJoin.finish_ok _ _ _ _ _
  · rename_i seen
    unfold Agreed
    simp only [seen]
    exact ⟨_,rfl,hl,rfl⟩

end Dynamic

end DCH.OracleArray.ProbeTree.Junction

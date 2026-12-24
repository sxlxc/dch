module

public import DCH.Merger.Machine.ScanPivotDynamicRecovered
public import DCH.Merger.Machine.ReplaceDirectCandidateFrame
import Mathlib.Tactic

/-! The two cached observations come from registers seven and eight of the source run itself. Their common recovery time is independent of the number of retained records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical


namespace Gaps
open CandidateWindow PointerMachine FingerTree.Code SourceSplice BridgeCode SharedHandle
open Cslib.Algorithms.Lean

variable {V T : Finset Point} {old : CandidateTable V} {new_ : CandidateTable T}
  {m : Mem} {root : ℕ} {before after_ : List Cell} {lo p hi : Point} {L : List Point}
  {src dst : ℕ → Option Row}

theorem with_cache (edit : CandidateRead.Stored old new_ before after_ root m lo p hi L)
    (unique : (before.map Cell.addr).Nodup)
    (past : (before.map Cell.addr).map src=old.data.toList.map (some ∘ view))
    (present : (after_.map Cell.addr).map dst=new_.data.toList.map (some ∘ view)) :
    ∃c,(recover m p).ret=some c ∧ (recover m p).time=34 ∧
      ∀i∈before.map Cell.addr, (∀w,src i=some w → w.point≠p) → c.load dst i=src i := by
  obtain ⟨pre,tail,fresh,a,z,b,out,prior,post,_,rfl,rfl,rfl,thread,left,right,
      _,_,_,_,previous,current⟩ := edit
  exact cached prior post thread left right previous current unique past present

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction

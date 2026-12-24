module

public import DCH.Merger.Machine.ScanPivotDynamicInvoke
import Mathlib.Tactic

/-! Actual source changes preserve every ordinary search on either exterior wing. All its internal links, cached separator addresses, retained finger, and credit are unchanged. The old test can be rerun on the new heap from the two archived exits. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Ordinary
open BridgeCode.Capture ReverseWing

variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {lo hi : Point} {L : List Point} {handle : ℕ} {reuse : Point → Option ℕ}
  {ans : CallResult (Model U d X)} {z : Index} {spent : ℕ}
local notation "left_" => List.toFinset (Inputs.side I d)
local notation "right_" => List.toFinset (Inputs.side U d)

private theorem labels (ok : w.Valid) :
    (cells d w.source.A w.source.B).map Cell.point=UpperChain (left_) := by
  obtain ⟨_,rep⟩ := ok.bridge.ready
  rw [←ok.legal.side_canonical]
  exact rep.side_points _

theorem transported {S : Finset Point} {G : Finset Shortcut} {v : SpliceView}
    {l r : Point} {dir : Bool} {u y : SiteEnd (left_) S G}
    (edit : CandidateRead.Delivered w handle lo v.old hi L reuse ans)
    (ok : w.Valid) (after : ans.state.Valid)
    (side : ReverseWing v (left_) (right_) l r dir)
    (hu : Before (l:=l) (r:=r) (d:=dir) u.point.1)
    (hy : Before (l:=l) (r:=r) (d:=dir) y.point.1)
    (old : Archived w.other u y)
    (ready : Loaded (segmentOf (layout w d) old.saved.rows) z spent (numericToken old.saved)) :
    ∃next : Archived ans.state.other (side.endpoint u hu) (side.endpoint y hy),
      next.saved.rows=ReverseWing.rebase (d:=dir) (v:=v) ans.state.other old.saved.rows ∧
      next.cell.energy=old.cell.energy ∧
      let xs := segmentOf (layout w d) old.saved.rows
      let ys := segmentOf (layout ans.state d) next.saved.rows
      xs=ys ∧ Window ans.state.source.heap ans.state.loc next.saved.rows ys ∧
      Loaded ys z spent (numericToken next.saved) ∧
      credit z spent (numericToken next.saved)=credit z spent (numericToken old.saved) ∧
      Marks next.saved.rows.size (row ys) (evaluate ans.state.source.heap u.redExit y.blueExit)
        next.saved.old := by
  obtain ⟨next,rows,_,token,cost⟩ := side.saved hu hy old ans.state.other
  obtain ⟨_,_,keys,_⟩ := side.rebase_spec old.saved.rows old.valid.1 old.frame hu hy
    old.valid.2.1.1.le ans.state.other
  have avoid : v.old ∉ old.saved.rows.items.map SiteInput.p := by
    intro found
    obtain ⟨c,m,hc⟩ := List.mem_map.mp found
    have far := side.within hu hy (old.valid.1.contained c m)
    rw [hc] at far
    have bounds := side.bounds_old
    cases dir
    · exact bounds.1.not_gt far
    · exact bounds.2.not_gt far
  obtain ⟨_,_,_,issued,_⟩ := edit
  let xs := segmentOf (layout w d) old.saved.rows
  let ys := segmentOf (layout ans.state d) next.saved.rows
  have eq : xs=ys := stable issued (labels ok) (labels after) old.frame.backing next.frame.backing
    (by rw [rows];exact keys.symm) avoid
  have win : Window ans.state.source.heap ans.state.loc next.saved.rows ys :=
    (stored after).2.slice next.frame.backing
  refine ⟨next,rows,cost,eq,win,?_,congrArg (credit z spent) token,?_⟩
  · change Loaded ys z spent (numericToken next.saved)
    rw [token,←eq]
    exact ready
  · have bits := win.marks next.valid.2.2.1
    rwa [side.red_exit u hu,side.blue_exit y hy] at bits

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction

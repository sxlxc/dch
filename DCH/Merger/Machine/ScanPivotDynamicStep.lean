module

public import DCH.Merger.Machine.ScanPivotDynamicSplice
import Mathlib.Tactic

/-! The left and right open archives that feed JoinRead determine the physical wing layouts. The direct step supplies the splice and the traversal through its new packet. The result covers the suspended JoinExecution branch followed by all later calls in the activating log. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open Dynamic TreeSplitter BridgeCode.Capture

variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {lo hi erased : Point} {L : List Point} {handle : ℕ} {reuse : Point → Option ℕ}
  {ans : CallResult (Model U d X)}
variable {T : Finset Point} {G : Finset Shortcut}
  {p q : PointCertificate (U.side d).toFinset T G} {read : ℝ → SiteInput (U.side d).toFinset} {s : GapState read p q}
  {sep : p.right.1<q.left.1} {full : Slice (SiteInput (U.side d).toFinset)} {rows : SliceRows p.origin q.origin full}
  {frame : CandidateFrame ans.state.other p.origin q.origin full}
  {keys : s.keys=full.items.map (fun u => u.p.1)}
  {l r : Tower Ptr 0}
  {E : Finset Point} {env : EdgeWindows (U.side d).toFinset E} {events : List (PhaseEvent (U.side d).toFinset T G)}
  {bands : List (StoredBand (U.side d).toFinset T G)} {ticks_ : ℕ}
local notation "cell_" => HeldCell.joined p q read s sep full rows frame keys
local notation "st_" => Archived.saved (HeldCell.active cell_)
local notation "xs_" => segmentOf (layout ans.state d) full
local notation "heap_" => ans.state.source.heap
local notation "loc_" => ans.state.loc



variable {a b : PointCertificate (I.side d).toFinset T G}
  {x y : EdgeEquality (I.side d).toFinset T G} {csp : ℕ}

theorem step (run : w.Step (w.loc erased) L reuse csp ans)
    (prior : w.Valid) (after : ans.state.Valid) (legal : LegalReplace I d erased L)
    (gone : erased∉L)
    (left : Archived w.other (.selected a) (.equality x))
    (right : Archived w.other (.equality y) (.selected b))
    (low : x.point.1<erased.1) (high : erased.1<y.point.1)
    (leftLayout : items l=(segmentOf (layout w d) left.saved.rows).map Ptr.cell)
    (rightLayout : items r=(segmentOf (layout w d) right.saved.rows).map Ptr.cell)
    (cols : s.keys=((OpenBoundary.window left).block.items++L.map Prod.fst++
        (OpenBoundary.window right).block.items))
    (call : JoinQuery (SplitterJoin.join (OpenBoundary.window left).block.ends
        (OpenBoundary.window right).block.ends (L.map Prod.fst)) p q read)
    (later : Closed ℝ ((OpenBoundary.window left).block.items++L.map Prod.fst++
        (OpenBoundary.window right).block.items))
    (said : call.answer=.pause later) (stored_ : HEq s.splitter later)
    {log : RecordedEvents env (.selected p) (.selected q) (st_) events}
    (clock : log.Output bands ticks_) :
    ∃k n,Executed (w:=w) (handle:=w.loc erased) (L:=L) (reuse:=reuse) (ans:=ans)
      (l:=l) (r:=r) (bands:=bands) log k n ∧
      k+n≤Dynamic.bank l+Dynamic.bank r+160*L.length+104+20068*ticks_ := by
  obtain ⟨u,v,edit⟩ := run.candidates prior legal gone
  have l_ : erased∉left.saved.rows.items.map SiteInput.p := by
    intro used
    obtain ⟨p,hp,name⟩ := List.mem_map.mp used
    have near : p.p.1≤x.point.1 := (left.valid.1.contained _ hp).2
    rw [name] at near
    exact low.not_ge near
  have r_ : erased∉right.saved.rows.items.map SiteInput.p := by
    intro used
    obtain ⟨p,hp,name⟩ := List.mem_map.mp used
    have near : y.point.1≤p.p.1 := (right.valid.1.contained _ hp).1
    rw [name] at near
    exact high.not_ge near
  exact splice edit prior after left.frame.backing right.frame.backing l_ r_
    leftLayout rightLayout
    (SplitterJoin.join (OpenBoundary.window left).block.ends (OpenBoundary.window right).block.ends
      (L.map Prod.fst))
    (OpenBoundary.window left).records rfl (OpenBoundary.window right).records
    cols call later said stored_ clock

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction

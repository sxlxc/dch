module

public import DCH.Merger.Machine.ScanPivotJoinSlice
public import DCH.Merger.Machine.ScanPivotJoinCharge
public import DCH.Merger.Machine.ReplaceDirectCandidateStep
import Mathlib.Tactic

/-! Both source tapes come from the actual heap and the stored candidate tables. Switching sides exchanges these tapes without rebuilding them. The recorded source splice performs the only pointer changes. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open BridgeCode.Capture EqualityIndex
variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {p : Point} {L : List Point} {handle csp : ℕ} {reuse : Point → Option ℕ}

def layout (w : Model I d X) (side : Bool) :=
  (cells side w.source.A w.source.B).map Cell.addr

theorem recorded (ok : w.Valid) (side : Bool)
    {Y : Finset Point} (table : CandidateTable Y) (src : Y=(I.side side).toFinset) :
    Memory w.source.heap w.loc table (layout w side) := by
  have base := ok.bridge
  obtain ⟨_,rep⟩ := base.ready
  let group := cells side w.source.A w.source.B
  have path : Thread w.source.heap (headers w.source.l w.source.r side) group := by
    unfold group
    cases side
    · exact rep.roots.leftSource
    · exact rep.roots.rightSource
  have names : ∀q∈group,Routing w.source.heap w.loc (fun z => w.source.room z true) q :=
    fun _ m => base.route (Reclaim.in_body (g:=side) m)
  exact memory path names (by rw [src,←ok.legal.side_canonical];exact rep.side_points _) table

def Stored (w : Model I d X) :=
  Memory w.source.heap w.loc w.table (layout w (!d)) ∧
  Memory w.source.heap w.loc w.other (layout w d)

theorem stored (ok : w.Valid) : Stored w :=
  ⟨recorded ok _ _ ok.fixedSet,recorded ok _ _ rfl⟩

theorem flip {z : Model I (!d) (I.side d).toFinset} {elapsed : ℕ}
    (run : Model.Turn I d w z elapsed) (ok : w.Valid) (csp : ℕ) :
    Stored z ∧ z.table=w.other ∧ (∀d,layout z d=layout w d) ∧ z.source=w.source ∧
      z.phi csp+w.deque≤w.phi csp := by
  obtain ⟨valid,eq,_⟩ := run.correct ok
  exact ⟨stored valid,by cases run;rfl,fun d => by rw [layout,eq];rfl,eq,run.deque ok csp⟩

theorem edited {ans : CallResult (Model (I.replace d p L) d X)}
    (step : w.Step (w.loc p) L reuse csp ans) (ok : w.Valid)
    (legal : LegalReplace I d p L) (gone : p∉L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L)) :
    Stored ans.state ∧ ∃lo hi,CandidateRead.Delivered w (w.loc p) lo p hi L reuse ans :=
  ⟨stored (step.correct ok legal gp gp' ex ex').2.valid,step.candidates ok legal gone⟩

end DCH.Merger.Physical.PaperReplace.Direct.Junction

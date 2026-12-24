module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartInside

/-! Create followed by a full, costed Replace. These two traces
share an actual locator table and the same depot. The replacement
bound uses the length of the geometric report. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Exchange Seeding Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Startup

variable {G K : Finset Shortcut} {tab : CandidateTable (I.side (!d)).toFinset}
  {other : CandidateTable (I.side d).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {s : Sites tab a b} {r : Opposite (K:=K) other s.bands}
local notation "N" => I.left.length+I.right.length

open Source

variable {X : Finset Point} {w : Reclaim.Depot I d X} {Y : Inputs}
  {ret : CallResult (Reclaim.Depot Y d X)}

theorem report_read (after_ : Reclaim.Return w L 125 ret) :
    ret.output.map ret.state.loc.deref=(I.report Y).map some := by
  rw [after_.report,List.map_map]
  exact List.map_congr_left (fun _ m => after_.read _ (List.mem_filter.mp m).1)

theorem report_cost (after_ : Reclaim.Return w L 125 ret) :
    ret.time+ret.state.phi 125≤w.phi 125+Reclaim.rate 125*(1+L.length+(I.report Y).length) := by
  have work := after_.work
  rwa [after_.report,List.length_map] at work

structure Completed (I : Inputs) (d : Bool) (p : Point) (L : List Point)
    (old : CallResult (Initial I d))
    (out : CallResult (Reclaim.Depot (I.replace d p L) d (I.side (!d)).toFinset)) : Prop where
  build : Runs I d old
  created : Created I d old
  pivot : old.state.loc.deref (old.state.loc.locate p)=some p
  execute : Reclaim.Run old.state (old.state.loc.locate p) L (fun _ => none) 125 out
  after_ : Reclaim.BothViews old.state L 125 out
  ordered : out.output.map out.state.loc.deref=(I.report (I.replace d p L)).map some
  cost : out.time+out.state.phi 125≤old.state.phi 125+
    Reclaim.rate 125*(1+L.length+(I.report (I.replace d p L)).length)
  peak : out.peak≤(22+Reclaim.extraPeak 125)*(1+I.left.length+I.right.length+L.length)

theorem one_call (initial : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (start : Crossed S V) (inside : Inside I d p L) :
    ∃old out,Completed I d p L old out := by
  obtain ⟨old,run,ok⟩ := create d initial gp ex start
  obtain ⟨out,exec,good,peak⟩ := replace ok.valid ok.boundaries legal gp gp' ex ex' inside
  exact ⟨old,out,run,ok,ok.read _ legal.exposed,exec,good,report_read good.toReturn,
    report_cost good.toReturn,peak⟩

end Startup

end DCH.Merger.Physical.PaperReplace

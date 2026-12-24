module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartDepot

/-! Charge creation and reserve the working storage for all its
passes. Each list cell, table field and scratch record after the source
run is charged by its allocating primitive, so the sum of their work
bounds their peak without any assumption about scratch reuse. -/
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

structure Build (I : Inputs) (d : Bool) where
  stage : Stage I d
  sides : Install.Lanes I d

namespace Build
variable (b : Build I d)

def time := b.stage.time+Install.Lanes.time b.stage+Install.stationCost b.stage

def result : CallResult (Reclaim.Depot I d S) :=
  ⟨Install.result b.stage b.sides,b.stage.res.output,b.time,b.stage.res.peak+b.time⟩

def Runs : Prop := b.stage.Runs ∧ b.sides.Runs b.stage

def Valid : Prop := b.stage.Valid ∧ b.sides.Valid b.stage

def rate (csp : ℕ) := Archive.housingRate csp+2200

variable {b}

theorem installed (ok : b.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    b.result.state.Valid ∧ Reclaim.reversible b.result.state.cabinet :=
  Install.checked ok.1 ok.2 gp ex

theorem paid (run : b.Runs) (ok : b.Valid) (gp : GeneralPosition I.points)
    (ex : exclusive I) (csp : ℕ) :
    b.result.time+b.result.state.phi csp≤rate csp*(1+I.left.length+I.right.length) ∧
    b.result.peak≤rate csp*(1+I.left.length+I.right.length) := by
  have start := ok.1.paid csp
  have wires := ok.2.cost
  have stations := Install.station_bound run.1 ok.1 gp ex
  have peak := ok.1.source.source.peak
  rw [rate,Nat.add_mul]
  change b.time+phi (I:=I) (d:=d) b.stage.arc.view.front b.stage.arc.view.back csp≤_ ∧
    b.stage.res.peak+b.time≤_
  unfold time
  constructor <;> omega

variable (d) in
theorem create (legal : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (crossed : Crossed S V) : ∃b : Build I d,b.Runs ∧ b.Valid := by
  obtain ⟨w,run,ok⟩ := Stage.create d legal gp ex crossed
  obtain ⟨v,code,good⟩ := Install.Lanes.create run ok
  exact ⟨⟨w,v⟩,⟨run,code⟩,ok,good⟩

end Build

end Startup

end DCH.Merger.Physical.PaperReplace

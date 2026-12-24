module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartCost

/-! Creation up to the public return. The crossing condition is on the
two input chains. The caller supplies no tape, index, handle or credit. -/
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

abbrev Initial (I : Inputs) (d : Bool) := Reclaim.Depot I d (I.side (!d)).toFinset

def Runs (I : Inputs) (d : Bool) (ret : CallResult (Initial I d)) :=
  ∃b : Build I d,b.Runs ∧ ret=b.result

structure Created (I : Inputs) (d : Bool) (ret : CallResult (Initial I d)) : Prop where
  valid : ret.state.Valid
  boundaries : Reclaim.reversible ret.state.cabinet
  read : ret.state.loc.Valid I
  output : ret.output=I.visible.map ret.state.loc.locate
  paid : ∀csp,ret.time+ret.state.phi csp≤Build.rate csp*(1+I.left.length+I.right.length)
  peak : ∀csp,ret.peak≤Build.rate csp*(1+I.left.length+I.right.length)
  live : ret.state.space≤22*(1+I.left.length+I.right.length)
  volume : ret.state.cabinet.arc.volume≤12*(I.left.length+I.right.length)

theorem Build.post {b : Build I d} (run : b.Runs) (ok : b.Valid)
    (gp : GeneralPosition I.points) (ex : exclusive I) : Created I d b.result := by
  obtain ⟨valid,both⟩ := installed ok gp ex
  have bill := paid run ok gp ex
  exact ⟨valid,both,valid.valid.valid_locators,ok.1.output,fun csp => (bill csp).1,
    fun csp => (bill csp).2,valid.fit.linear valid.valid gp ex,ok.1.initial.space⟩

variable (d) in
theorem create (legal : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (crossed : Crossed S V) :
    ∃ret : CallResult (Initial I d),Runs I d ret ∧ Created I d ret := by
  obtain ⟨b,run,ok⟩ := Build.create d legal gp ex crossed
  exact ⟨b.result,⟨b,run,rfl⟩,Build.post run ok gp ex⟩

end Startup

end DCH.Merger.Physical.PaperReplace

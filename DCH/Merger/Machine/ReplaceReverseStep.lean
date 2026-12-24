module

public import DCH.Merger.Machine.ReplaceReverseInput

/-! The reverse shortcut pass reads the stationary source, executes exactly the windows from this phase-II publication, and returns new extent links and marker spacing. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open ReverseJobs
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {tags : Point → EdgeNames}

variable {store : CutStore} {fixed : Point → EdgeNames} {sweep : Sweep} {N : Finset Shortcut}

noncomputable def RepairTrace.ReverseStep (r : RepairTrace x) (store : CutStore)
    (fixed : Point → EdgeNames) (sweep : Sweep) (N : Finset Shortcut) : Prop :=
  ∃array,∃stream : PhaseStream r.slice.edit array r.effort,
    stream.Second x.post.view u.rev (x.post.valid.packetArray x.back) r.slice.reverse ∧
    VisitedSecond stream x.post.view u.rev (x.post.valid.packetArray x.back) x.next (u.aux.guard u.faces)
      (u.aux.reader x.v.heap d) r.built r.slice.reverse.blocks ∧
    ReverseJobs.Run stream x.post.view u.rev r.slice.reverse r.built store.ranges store.edge
      (x.reverseLinks fixed) sweep N

def Opened.sweepCall (x : Opened s u p L) (store : CutStore) (fixed : Point → EdgeNames) (sweep : Sweep) :=
  sweep.call store.edge (x.reverseLinks fixed)

theorem RepairTrace.Checked.sweep_exists (ok : r.Checked lo hi csp) (stored : store.Linked s d u.K fixed) :
    ∃sweep N, r.ReverseStep store fixed sweep N := by
  obtain ⟨active,links⟩ := ok.reverse_fields stored
  obtain ⟨array,stream,second,pass⟩ := ok.second
  obtain ⟨sweep,N,run⟩ := ReverseJobs.execute pass ok.sub active links
  exact ⟨sweep,N,array,stream,second,pass,run⟩

theorem RepairTrace.ReverseStep.paid (step : r.ReverseStep store fixed sweep N) :
    (x.sweepCall store fixed sweep).time+46400*columnPotential S T ≤
      372800*r.effort+46400*columnPotential S V+143200*L.length+68568001 := by
  obtain ⟨_,_,_,_,run⟩ := step
  have paid := run.paid
  rw [x.post.fresh] at paid
  exact paid

theorem RepairTrace.ReverseStep.finish (step : r.ReverseStep store fixed sweep N) (ok : r.Checked lo hi csp)
    (legal : LegalReplace I d p L) :
    let result := (x.sweepCall store fixed sweep).ret
    ∃next,Applied store.ranges result.1 next ∧
      ReadyCuts T S u.K N (fields r.slice.reverse.selections r.slice.reverse.crossings)
        (reverseZone S T u.G) next result.2 := by
  obtain ⟨_,_,_,_,run⟩ := step
  obtain ⟨fr⟩ := ok.fringe
  have model := RoofSite.on_domains fr.gp fr.dis
    (fun k mk => (fr.cuts k mk).shrink (Set.Subset.rfl : upperClosure S⊆_) fr.shrink) ok.start.bracket.domain
  exact run.ready fr model (ok.kept legal) ok.bill.low ok.bill.high

end DCH.Merger.Physical.PaperReplace

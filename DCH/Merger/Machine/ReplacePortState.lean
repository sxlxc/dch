module

public import DCH.Merger.Machine.ReplaceTapePorts
public import DCH.Merger.Machine.SourceFaceRegistry

/-! The stationary port invariant carries the edge labels and the two slots of each source edge through the update. -/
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

open ClipAccess
variable {img : SourceImage (I.replace d p L)} {newTags newFixed : Point → EdgeNames}

variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {initial : Point → EdgeNames}

variable {ports : SourceFace.Slots}

variable {X : Finset Point} {table : CandidateTable X} {other : CandidateTable (I.side d).toFinset}
  {K : Finset Shortcut} {start : ℕ} {selected : Point → ℕ}
  {sta : EdgeTape (UpperChain X) EdgeLabels} {archive : IndexedArchive table other K}

structure IndexedArchive.Ported (a : IndexedArchive table other K) (store : CutStore) (s : SourceImage I)
    (start : ℕ) (selected : Point → ℕ) (tags fixed : Point → EdgeNames) (ports : SourceFace.Slots)
    (sta : EdgeTape (UpperChain X) EdgeLabels) : Prop where
  tapes : a.Taped (d:=d) store s start selected tags fixed
  source : OriginTape (cells (!d) s.A s.B) sta
  index : PortIndex (cells (!d) s.A s.B) X K ports

theorem IndexedArchive.Ported.lookup
    (ok : archive.Ported (d:=d) store s start selected tags fixed ports sta)
    (gp : GeneralPosition I.points) (ex : exclusive I)
    {book : StationStore} {names : SiteEnd X (I.side d).toFinset archive.G → ℕ}
    {port : SiteEnd X (I.side d).toFinset archive.G → EndPort}
    (line : StationLine book names port archive.forward)
    (addr : ∀g,names (.equality g)=(archive.faces g.point).addr) :
    ∃thread,RowViews X K thread ∧
      (fingerView book sta ports thread).Valid (cells (!d) s.A s.B) archive.faces X V archive.G K := by
  have rep := ok.tapes.base
  have house := rep.main.housed
  obtain ⟨thread,links⟩ := row_views X K
  obtain ⟨gen,apart⟩ := input_geometry I d gp ex
  rw [←house.source] at gen apart
  have points := SourceImage.points house.links (!d)
  rw [←house.source] at points
  exact ⟨thread,links,port_fingers points ok.source ok.index line addr house.cuts rep.localCut
    house.inner gen apart rep.crossings links⟩

theorem RepairTrace.ForwardStep.source_tape (step : r.ForwardStep img edge tags handle lo hi reuse csp)
    (resident : u.Resident s) : OriginTape (cells (!d) img.A img.B) u.sta := by
  rw [step.cells_after,show x.post.chain (!d)=cells (!d) s.A s.B by cases d <;> rfl]
  exact resident.tape

end DCH.Merger.Physical.PaperReplace

module

public import DCH.Merger.Machine.ReplaceStationDispatch

/-! The represented station line and the two stationary port fields together support both reverse crossing queries. The source seeds are prepared once and retained across the edit. -/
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

open Stations
variable {book : StationStore} {idx : Seeds}
local notation "oldNames" => Stations.directory d u.selected u.owners u.faces
local notation "nextNames" => Stations.directory d u.selected a.owners a.faces

structure IndexedArchive.Stationed (a : IndexedArchive table other K) (store : CutStore) (s : SourceImage I)
    (start : ℕ) (selected : Point → ℕ) (tags fixed : Point → EdgeNames) (ports : SourceFace.Slots)
    (sta : EdgeTape (UpperChain X) EdgeLabels) (idx : Seeds) (book : StationStore) : Prop where
  ported : a.Ported (d:=d) store s start selected tags fixed ports sta
  seeds : idx.Valid (cells (!d) s.A s.B) X selected
  line : let n := Stations.directory d selected a.owners a.faces
         StationLine book n.atSite n.port a.forward

theorem IndexedArchive.Stationed.fingers
    (ok : archive.Stationed (d:=d) store s start selected tags fixed ports sta idx book)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    ∃thread,RowViews X K thread ∧
      (fingerView book sta ports thread).Valid (cells (!d) s.A s.B) archive.faces X V archive.G K :=
  ok.ported.lookup gp ex ok.line (fun _ => rfl)

def Slab.Canonical (u : Slab I d) := u.nameAt=(Stations.directory d u.selected u.owners u.faces).atSite

theorem Slab.Resident.seed_setup (resident : u.Resident s)
    (placement : OwnerLayout I d u.start u.rows u.selected u.owners) :
    let data := buildSeeds 0 (cells (!d) s.A s.B) u.ids.toList
    data.ret.Valid (cells (!d) s.A s.B) S u.selected ∧ data.time=20*(cells (!d) s.A s.B).length+1 := by
  have ok := resident.housed placement
  obtain ⟨_,ready⟩ := resident.bridge.ready
  have unique : ((cells (!d) s.A s.B).map Cell.addr).Nodup := by
    cases d
    · exact ready.roots.rightSource.unique.tail
    · exact ready.roots.leftSource.unique.tail
  have ids : u.ids.toList=(UpperChain S).map u.selected := by simp [resident.fixed]
  rw [ids]
  exact build_correct (SourceImage.points resident.bridge (!d)) unique (selected_unique ok)

theorem Slab.Resident.stationed (resident : u.Resident s)
    (ported : (u.archive edge).Ported (d:=d) store s u.start u.selected initial fixed ports u.sta)
    (canonical : u.Canonical) (seeds : idx.Valid (cells (!d) s.A s.B) S u.selected) :
    (u.archive edge).Stationed (d:=d) store s u.start u.selected initial fixed ports u.sta idx u.book := by
  have line := resident.stations
  rw [show u.nameAt=Names.atSite oldNames from canonical] at line
  exact ⟨ported,seeds,line⟩

end DCH.Merger.Physical.PaperReplace

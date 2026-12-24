module

public import DCH.Merger.Machine.ReplaceDecoded
public import DCH.Merger.Machine.ReplaceStationedCall

/-! Account for decoding the input shells, replacing the changed outgoing edges and publishing the new clipped strip. Both sides have an edge index after the update. -/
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

variable {front : SourceFace.Slots} {call : TimeM ℕ StationStore}

structure IndexedArchive.Shelled (a : IndexedArchive table other K) (store : CutStore) (s : SourceImage I)
    (start : ℕ) (selected : Point → ℕ) (tags fixed : Point → EdgeNames) (ports front : SourceFace.Slots)
    (sta : EdgeTape (UpperChain X) EdgeLabels) (idx : Seeds) (book : StationStore) : Prop where
  stationed : a.Stationed (d:=d) store s start selected tags fixed ports sta idx book
  index : PortIndex (cells d s.A s.B) V a.G front

def RepairTrace.withShells (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames)
    (store : CutStore) (fixed : Point → EdgeNames) (sweep : Sweep) (ports front : SourceFace.Slots)
    (call : TimeM ℕ StationStore) :=
  let first := x.localRead front edge
  let main := appendWork (r.withPorts edge tags store fixed sweep ports) call
  let last := r.frontPorts edge tags front
  CallResult.mk (main.state,last.ret) main.output (first.time+main.time+last.time)
    (first.time+main.peak+last.time)

def shellConstant (csp : ℕ) := 8*indexedFee stationScale csp+1934
def shellPeak (csp : ℕ) := 8*indexedPeak stationScale csp+1934

def IndexedArchive.shellPhi {X Y : Finset Point} {tab : CandidateTable X} {t : CandidateTable Y}
    {K : Finset Shortcut} (I : Inputs) (d : Bool) (a : IndexedArchive tab t K) (csp : ℕ) :=
  8*a.indexedPhi I d stationScale csp

theorem RepairTrace.shell_bound
    (local_ : (x.localRead front edge).time≤624)
    (write : (r.frontPorts edge tags front).time≤656*L.length+1310+7*(r.frontDraw edge tags).time)
    (paid : let main := appendWork (r.withPorts edge tags store fixed sweep ports) call
            main.time+a.indexedPhi (J) d stationScale csp≤(u.archive edge).indexedPhi I d stationScale csp+
              indexedFee stationScale csp*(1+L.length+main.output.length))
    (space : (appendWork (r.withPorts edge tags store fixed sweep ports) call).peak≤
      s.heap.keys.card+indexedPeak stationScale csp*(1+I.left.length+I.right.length+L.length)) :
    let out := r.withShells edge tags store fixed sweep ports front call
    out.time+a.shellPhi (J) d csp≤
      (u.archive edge).shellPhi I d csp+shellConstant csp*(1+L.length+out.output.length) ∧
    out.peak≤s.heap.keys.card+shellPeak csp*(1+I.left.length+I.right.length+L.length) := by
  have first : s.heap.keys.card≤r.out.peak := by
    change _≤r.prefix+max (openPeak s.heap L.length) r.res.peak
    unfold openPeak
    omega
  unfold shellConstant shellPeak IndexedArchive.shellPhi
  dsimp only
  rw [Nat.add_mul (8*indexedFee stationScale csp),Nat.add_mul (8*indexedPeak stationScale csp)]
  simp only [withShells,appendWork,withPorts,threaded,both,fwd,Nat.mul_assoc] at paid space ⊢
  omega

end DCH.Merger.Physical.PaperReplace

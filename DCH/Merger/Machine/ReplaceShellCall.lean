module

public import DCH.Merger.Machine.ReplaceShellCost

/-! Replace in an interior slab with a local clipped contact. The input packet identifies all three marks and the predecessor. Both outgoing shell indices are restored and paid for on this execution. -/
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

theorem Slab.Resident.replace_contact (resident : u.Resident s)
    (placement : OwnerLayout I d u.start u.rows u.selected u.owners)
    (inc : Incidences u.ranges edge) (stored : store.Linked s d u.K fixed)
    (index : PortIndex (cells (!d) s.A s.B) S u.K ports)
    (fields : PortIndex (cells d s.A s.B) V u.G front)
    (contact : SourceFace.Covered V u.G lo.1 hi.1)
    (canonical : u.Canonical) (seeds : idx.Valid (cells (!d) s.A s.B) S u.selected)
    (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (inside : u.Interior p lo hi)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf s.A s.B).owns I q i) (large : 125≤csp) :
    ∃(x : Opened s u p L) (r : RepairTrace x) (img : SourceImage (J)) (tags : Point → EdgeNames)
      (sweep : Sweep) (N : Finset Shortcut) (a : IndexedArchive u.table x.next N) (updated : CutStore)
      (initial newTags newFixed : Point → EdgeNames) (call : TimeM ℕ StationStore),
      let out := r.withShells edge tags store fixed sweep ports front call
      r.ForwardStep img edge tags (locate s.es p) lo hi reuse csp ∧ r.ReverseStep store fixed sweep N ∧
      (u.archive edge).Shelled (d:=d) store s u.start u.selected initial fixed ports front u.sta idx u.book ∧
      (UpperChain (discretize V u.G)).map initial=u.labels ∧
      r.BothConnected edge tags store fixed sweep a updated ∧
      r.TapeWrites edge tags store fixed sweep a newTags newFixed ∧
      a.Shelled (d:=d) updated img u.start u.selected newTags newFixed out.state.1.1.2 out.state.2 u.sta idx out.state.1.2 ∧
      r.LocalInput front edge ∧ (x.localRead front edge).time≤624 ∧
      r.StationWrites idx a call ∧ call.time≤stationScale*r.allowance ∧
      a.volume≤12*((J).left.length+(J).right.length) ∧
      r.loc.Valid (J) ∧ (∀q∈(J).visible,(wideInterface (afterFeed d)).read out.state.1.1.1.1 (r.loc.locate q)=some q) ∧
      out.output=(I.report (J)).map r.loc.locate ∧
      (∀q∈I.visible,q∈(J).visible → r.loc.locate q=locate s.es q) ∧
      (∀q∈I.points,q∈(J).points → locate img.es q=locate s.es q) ∧
      out.time+a.shellPhi (J) d csp≤(u.archive edge).shellPhi I d csp+shellConstant csp*(1+L.length+out.output.length) ∧
      out.peak≤s.heap.keys.card+shellPeak csp*(1+I.left.length+I.right.length+L.length) := by
  obtain ⟨x,r,img,tags,sweep,N,a,updated,initial,newTags,newFixed,call,step,back,old,labels,linked,written,
    fresh,writes,cost,size,valid,read_,report,alive,keep,paid,peak⟩ :=
    resident.replace_stationed placement inc stored index canonical seeds legal gone gp gp' ex ex' ⟨inside,fun _ => contact⟩ policy large
  obtain ⟨fee,_,local_⟩ := step.decode resident fields inc
  obtain ⟨front_,charge⟩ := step.front_ports written resident legal fields
  exact ⟨x,r,img,tags,sweep,N,a,updated,initial,newTags,newFixed,call,step,back,⟨old,fields⟩,labels,linked,
    written,⟨fresh,front_⟩,local_ contact,fee,writes,cost,size,valid,read_,report,alive,keep,
    RepairTrace.shell_bound fee charge paid peak⟩

end DCH.Merger.Physical.PaperReplace

module

public import DCH.Merger.Machine.ReplaceTapeBudget

/-! A single interior replacement through reconstruction of both labelled clipped chains. All outputs, including the ordered locator report, use the same reached call and its own time and peak. -/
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

theorem Slab.Resident.replace_threaded (resident : u.Resident s)
    (placement : OwnerLayout I d u.start u.rows u.selected u.owners)
    (inc : Incidences u.ranges edge) (stored : store.Linked s d u.K fixed)
    (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (inside : u.Repairable p lo hi)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf s.A s.B).owns I q i) (large : 125≤csp) :
    ∃(x : Opened s u p L) (r : RepairTrace x) (img : SourceImage (J)) (tags : Point → EdgeNames)
      (sweep : Sweep) (N : Finset Shortcut) (a : IndexedArchive u.table x.next N) (updated : CutStore)
      (initial newTags newFixed : Point → EdgeNames),
      let out := r.threaded edge tags store fixed sweep
      r.ForwardStep img edge tags (locate s.es p) lo hi reuse csp ∧ r.ReverseStep store fixed sweep N ∧
      (u.archive edge).Taped (d:=d) store s u.start u.selected initial fixed ∧
      (UpperChain (discretize V u.G)).map initial=u.labels ∧
      r.BothConnected edge tags store fixed sweep a updated ∧
      r.TapeWrites edge tags store fixed sweep a newTags newFixed ∧
      a.Taped (d:=d) updated img u.start u.selected newTags newFixed ∧ a.volume≤12*((J).left.length+(J).right.length) ∧
      r.loc.Valid (J) ∧ (∀q∈(J).visible,(wideInterface (afterFeed d)).read out.state.1 (r.loc.locate q)=some q) ∧
      out.output=(I.report (J)).map r.loc.locate ∧
      (∀q∈I.visible,q∈(J).visible → r.loc.locate q=locate s.es q) ∧
      (∀q∈I.points,q∈(J).points → locate img.es q=locate s.es q) ∧
      out.time+a.tapePhi (J) d csp≤(u.archive edge).tapePhi I d csp+tapeConstant csp*(1+L.length+out.output.length) ∧
      out.peak≤s.heap.keys.card+tapePeak csp*(1+I.left.length+I.right.length+L.length) := by
  obtain ⟨x,r,img,tags,sweep,N,a,updated,step,back,_,linked,base,size,valid,read_,report,alive,keep,paid,peak⟩ :=
    resident.replace_paired placement inc stored legal gone gp gp' ex ex' inside policy large
  obtain ⟨initial,start,labels⟩ := resident.taped placement inc stored
  obtain ⟨⟨newTags,newFixed,written,ready⟩,forward,reverse⟩ := step.writes back resident inc stored linked base
  exact ⟨x,r,img,tags,sweep,N,a,updated,initial,newTags,newFixed,step,back,start,labels,linked,written,
    ready,size,valid,read_,report,alive,keep,RepairTrace.threaded_cost forward reverse paid peak⟩

end DCH.Merger.Physical.PaperReplace

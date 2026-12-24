module

public import DCH.Merger.Machine.ReplaceCabinetTrace

/-! An interior replacement from a stored merger to another stored merger with one trace and one potential. The direction parameter covers either choice of the moving input. -/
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

open Set
variable {old now : GuideFields} {stamp : TimeM ℕ GuideFields} {cached : Stations.Guide}
local notation "lc" => Prod.fst (SiteEnd.point (RepairSlice.i (ExecutionBundle.slice r)))
local notation "rc" => Prod.fst (SiteEnd.point (RepairSlice.j (ExecutionBundle.slice r)))

variable {newFront newPorts : SourceFace.Slots}

namespace Cabinet
variable {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}

theorem Valid.replace_contact (ok : f.Valid) (legal : LegalReplace I d p L)
    (gone : p∉(J).points) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : f.Interior p lo hi)
    (contact : f.Contact lo hi)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf f.image.A f.image.B).owns I q i)
    (large : 125≤csp) :
    ∃out,Executes I d p L (f.locateAt p) lo hi reuse csp f out ∧ Returned f p L csp out := by
  have src := ok.source
  subst X
  obtain ⟨v,resident,rows⟩ := ok.readable gp ex
  have line := ok.shelled.stationed
  have orig := line.ported
  have base := orig.tapes.base
  have held : f.store.Linked f.image d f.K f.fixed := ⟨base.back,orig.tapes.reverse⟩
  obtain ⟨x,r,img,tags,sweep,N,a,updated,initial,newTags,newFixed,call,step,back,_,_,linked,written,
    fresh,decoded,_,writes,_,size,_,_,report,_,keep,paid,peak⟩ :=
    resident.replace_contact base.main.housed.placement base.main.links held orig.index ok.shelled.index
      contact rfl line.seeds legal gone gp gp' ex ex' ⟨inside.1,inside.2⟩ policy large
  obtain ⟨stamp,run,guard,cost⟩ := step.renew_guide linked written writes ok fresh gp ex gp' ex'
  let t : Trace f p L := ⟨v,x,r,img,tags,sweep,N,a,updated,newTags,newFixed,call,stamp⟩
  have valid : t.result.state.Valid := guard
  obtain ⟨bill,space⟩ := RepairTrace.guard_bound cost paid peak
  refine ⟨t.result,.contact t ⟨resident,rows,decoded,step,back,linked,written,writes,run⟩,
    ⟨valid,valid.valid_locators,?_,keep,bill,space,size⟩⟩
  apply report.trans
  apply List.map_congr_left
  intro q m
  have seen : q∈(J).visible := (List.mem_filter.mp m).1
  exact (step.housed.2.2.2.2.2.2.2.2.1 q (upperVertices_subset _ (mem_upperChain.mp seen))).symm

/-- The public call supplies fresh cells for the replacement list. -/
theorem Valid.replace_fresh (ok : f.Valid) (legal : LegalReplace I d p L)
    (gone : p∉(J).points) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : f.Interior p lo hi)
    (contact : f.Contact lo hi) :
    ∃out,Executes I d p L (f.locateAt p) lo hi (fun _ => none) 125 f out ∧ Returned f p L 125 out :=
  ok.replace_contact legal gone gp gp' ex ex' inside contact
    (fun _ _ _ impossible => nomatch impossible) le_rfl

end Cabinet

end DCH.Merger.Physical.PaperReplace

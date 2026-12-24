module

public import DCH.Merger.Machine.ReplaceReleaseState

/-! Follow the recovery witnesses of a contact edit to the two streams used for reclamation. No additional heap search is needed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {X : Finset Point}


namespace Reclaim
variable {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {index : FieldsAt} {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}
  {lost : List Row} {issued : List Bundle}

theorem contact_cleanup (old : Ready f₀ index) (run : tr.Runs handle lo hi reuse csp)
    (valid : tr.result.state.Valid) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf f₀.image.A f₀.image.B).owns I q i) :
    ∃lost issued,Captured tr lost issued ∧ Closed tr.result.state index lost issued ∧
      (clean tr.after_.heap index lost issued).time≤tr.repair.allowance+3 := by
  let x := tr.opened
  let u := f₀.slab tr.view
  have step := run.forward
  have ok := step.checked
  have resident := run.source
  have rep := resident.bridge
  unfold SourceImage.links at rep
  obtain ⟨_,tab⟩ := rep.ready
  obtain ⟨ent⟩ := ok.start.entry
  obtain ⟨record,trace,_,owners,faces⟩ := recovered run
  obtain ⟨arr,stream,_⟩ := ok.second
  obtain ⟨z,batch,k,lost,born,es',dest,now,next,fin⟩ := trace.final_rows
  have supplied := rep.bases policy x.post.packetPoints step.runs.init.bases
  have layout := old.valid.shelled.stationed.ported.tapes.base.main.housed.placement
  have input := resident.rows.owner_input ent rep legal supplied ok.start.index layout
  have prot := ent.protected_events tab legal gp ex rep.events ok.start.bases
  have fresh := trace.issues stream tab.legal legal gp gp' ex ex' prot
  obtain ⟨heap,root,l,r,dir,left,right,room,names,_⟩ := step.housed
  have heap_ : tr.after_.heap=tr.repair.res.state.heap := heap
  have end_ : Target record x.post tr.repair.res.state.heap f₀.image.dir u.start x.room
      u.selected u.owners tr.next :=
    ⟨valid,heap_,root,l,r,dir,room,left,right,fun q m => (names q m).trans (ok.main.points q m),
      rfl,rfl,owners,faces⟩
  let out := (EqualityIndex.interior tr.repair.slice.edit.window.live).map (fun q => (record.items q).out)
  have ret := clean_after fin resident.rows rep old.fields end_ input fresh ok.start.registry
    ok.start.marked.resident.directory.links ok.start.marked.header legal gone gp gp' ex ex' stream old.fit
    ok.start.stored ok.main.retained
  obtain ⟨new,fit,fields,bound,nd,live⟩ := ret
  refine ⟨lost,out,⟨record,trace,owners,faces,rfl,z,batch,k,born,es',dest,now,next,fin⟩,
    ⟨?_,nd,?_⟩,?_⟩
  · rw [cleaned_eq]
    change Ready (release tr.next (releases index lost out)) (clean tr.after_.heap index lost out).ret.2
    rw [heap_]
    exact ⟨new,fit,fields⟩
  · change ∀i∈releases index lost out,i∈tr.after_.heap.keys
    rw [heap_]
    exact live
  · rw [heap_]
    apply bound.trans
    unfold RepairTrace.allowance
    omega

end Reclaim

end DCH.Merger.Physical.PaperReplace

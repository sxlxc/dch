module

public import DCH.Merger.Machine.ReplaceReleaseState

/-! If one shortcut spans the whole edit, the event fields need no writes. Finite event membership, both private ownership maps and the number of sites remain fixed. -/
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

theorem quiet_balance (old : Ready f₀ index) (run : silent.Runs handle reuse)
    (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    Fits silent.next ∧ Indexed (J) silent.next.arc.owners silent.next.arc.faces index := by
  have same := Opened.finite_fixed (x:=silent.opened) silent.edit run.source legal gp gp' ex ex'
  have cap : f₀.image.heap.keys.card≤capacity I d f₀.arc.rows.length := old.fit
  have count := run.stored
  have mem := run.balance
  obtain ⟨_,tab⟩ := run.source.bridge.ready
  have size := silent.opened.post.source_count tab
  constructor
  · change silent.image.heap.keys.card≤capacity (J) d f₀.arc.rows.length
    unfold capacity at cap ⊢
    rw [fixed_source,same]
    omega
  · exact ⟨fun q hit => old.fields.fetch q (same ▸ hit),fun i m => by
      obtain ⟨q,mq,id⟩ := old.fields.domain i m
      exact ⟨q,same.symm ▸ mq,id⟩⟩

theorem nothing (old : Ready f index) : Closed f index [] [] := by
  exact ⟨old,List.nodup_nil,fun _ m => nomatch m⟩

theorem blank_cleanup (old : Ready f₀ index) (run : silent.Runs handle reuse)
    (valid : silent.result.state.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    Closed silent.result.state index [] [] := by
  obtain ⟨fit,fields⟩ := quiet_balance old run legal gp gp' ex ex'
  exact nothing ⟨valid,fit,fields⟩

theorem quiet_reserve (run : silent.Runs handle reuse) (legal : LegalReplace I d p L)
    (csp : ℕ) :
    silent.next.arc.reserve csp≤f₀.arc.reserve csp+7*(csp+3)*L.length := by
  have credit := silent.opened.blank_cert legal f₀.arc.forward.selected
    (f₀.arc.reverse.selections.image PointCertificate.origin) csp
  simp only [Cabinet.BlankTrace.next,Opened.blankArchive,IndexedArchive.reserve,
    Cabinet.slab,silent.edit.origins,silent.edit.energy,run.renewed.origins,run.renewed.energy]
  unfold archivePotential
  rw [Nat.mul_assoc]
  omega

end Reclaim

end DCH.Merger.Physical.PaperReplace

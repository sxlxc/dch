module

public import DCH.Merger.Machine.ReplaceDirectPost

import Mathlib.Tactic

/-! Complete contact case from the represented merger and its input locator. The caller supplies no trace, window, shortcut plans, allocation choices or postcondition. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open ClipAccess
variable {X Y : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
local notation "changes_" => LegalReplace I d p L
local notation "editIn_" => Model.Interior w p lo hi
local notation "contactIn_" => Model.Contact w lo hi
local notation "bases_" => basesOf (SourceImage.A (Model.source w)) (SourceImage.B (Model.source w))

theorem Model.Valid.replace_contact (ok : w.Valid)
    (legal : changes_) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (inside : editIn_) (contact : contactIn_) (large : 125≤csp)
    (policy : ∀q∈L,∀i,reuse q=some i → (bases_).owns I q i) :
    ∃out,ContactCall I d p L (w.loc p) lo hi reuse csp w out ∧ Post w p L reuse csp out := by
  have source := ok.fixedSet
  subst X
  obtain ⟨v,seen⟩ := ok.interpret gp ex
  obtain ⟨x,plan,seq,ret,run,step,_⟩ :=
    seen.rep.replace legal gone gp gp' ex ex' ⟨inside.1,inside.2⟩ contact large policy
  have inc : Incidences v.slab.ranges w.moving.store.edge := ok.moving.guard.2.2
  have linked : w.fixed.store.Linked w.source d v.slab.K w.fixed.tags := ⟨ok.fixed.guard,ok.fixed.tags⟩
  obtain ⟨inst,writes,installed⟩ :=
    step.install run seen.rep legal inc linked ok.fixed.contacts
  have input := (step.start.decode seen.rep inc plan).2.2 contact
  let t : ContactTrace w p L := ⟨v,x,plan,seq,ret,inst⟩
  have call : t.Runs (w.loc p) lo hi reuse := ⟨seen,input,run,writes⟩
  exact ⟨t.result lo hi,.run t call step installed,t.post ok call step installed⟩

end Direct

end DCH.Merger.Physical.PaperReplace

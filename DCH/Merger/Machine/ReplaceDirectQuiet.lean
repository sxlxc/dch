module

public import DCH.Merger.Machine.ReplaceDirectQuietPost

import Mathlib.Tactic

/-! Execute a no-contact Replace directly from the represented state. The decoder reads the source triple before the guarded branch. -/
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

theorem Model.Valid.replace_quiet (ok : w.Valid)
    (legal : changes_) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (inside : editIn_) (empty : ¬contactIn_) (csp : ℕ)
    (policy : ∀q∈L,∀i,reuse q=some i → (bases_).owns I q i) :
    ∃out,QuietCall I d p L (w.loc p) lo hi reuse csp w out ∧ Post w p L reuse csp out (quietRate csp) := by
  have source := ok.fixedSet
  subst X
  obtain ⟨v,seen⟩ := ok.interpret gp ex
  obtain ⟨x,step⟩ := seen.rep.enter legal gone ex ex' gp ⟨inside.1,inside.2⟩ policy
  have edit := step.blank seen.rep legal empty
  obtain ⟨lp,rp,miss,_⟩ := step.decode_blank seen.rep ok.moving.contacts w.moving.store.edge edit
  obtain ⟨back,renew⟩ := edit.opposite ok.ready.geometry.front w.arc.main w.arc.rev x.next
  obtain ⟨call,img,exec,frame⟩ := step.quiet_publish seen.rep legal gone gp gp' ex ex' edit csp
  have bits := edit.bits
  rw [x.post.fresh] at bits
  let q : QuietTrace w p L lo hi := ⟨v,x,edit,back,call,img⟩
  have run : q.Runs (w.loc p) reuse :=
    ⟨seen,step.reads.source,lp,rp,miss,step.reads.candidates,bits,renew,exec,frame.heap,frame.cells⟩
  exact ⟨q.result,.run q run step frame,q.post ok step run frame legal gp gp' ex ex'⟩

end Direct

end DCH.Merger.Physical.PaperReplace

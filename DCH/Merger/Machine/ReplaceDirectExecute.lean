module

public import DCH.Merger.Machine.ReplaceDirectScans

import Mathlib.Tactic

/-! Existence of both measured scans from the prepared source splice and the previous shared search fields. -/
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

variable {cells_ : StorageView} {guide : Stations.Guide}
local notation "rep_" => Presented s u cells_ guide
local notation "hit_" => InteriorEdit I d p lo hi (Slab.G u) (Slab.low u) (Slab.high u)
local notation "contact_" => SourceFace.Covered V (Slab.G u) (Prod.fst lo) (Prod.fst hi)

variable {plan : Plan x}
local notation "edit_" => RepairSlice.edit (Plan.slice plan)
local notation "fr_" => FringeInput (RepairSlice.part (Plan.slice plan)) (Slab.rev u) (SplicePost.view (Opened.post x)) lo hi T
local notation "targ_" => RepairSlice.forward (Plan.slice plan)
local notation "inv_" => RepairSlice.reverse (Plan.slice plan)
local notation "back_" => SpliceView.Valid.packetArray (SplicePost.valid (Opened.post x)) (Opened.back x)

variable {seq : Scans plan}
local notation "first_" => Spine.address (SiteEnd.point (Slab.high u)) (RepairSlice.i (Plan.slice plan))
local notation "last_" => Spine.address (SiteEnd.point (Slab.high u)) (RepairSlice.j (Plan.slice plan))
local notation "leads_" => Spine.Leads.load (StorageView.leads cells_) (StorageView.links cells_) d
  (Slab.ids u) first_ last_ lo hi

theorem Plan.Valid.execute (checked : plan.Valid lo hi csp) (opened : Open x handle lo hi reuse)
    (read_ : plan.Reads cells_ guide.contacts) (rep : rep_)
    (legal : LegalReplace I d p L) (gp : GeneralPosition (J).points) (ex : exclusive (J)) :
    ∃seq : Scans plan,seq.Runs cells_ lo hi ∧ seq.Valid cells_ lo hi := by
  obtain ⟨entry⟩ := opened.entry
  obtain ⟨fr⟩ := checked.fringe
  let w := checked.window opened fr
  obtain ⟨_,_,ok,_⟩ := read_.entries
  have tapes := plan.clip.renew.both entry rep.tape
  obtain ⟨arg,image,src,forward,load_,cost,run,emit,images,same,one⟩ :=
    w.forward_scan plan.phase checked.tape entry legal gp ex rfl rfl fr (x.post.pivot_visible legal)
      checked.reached checked.gap rep.live rep.lead rep.fixed tapes u.valid ok
  have reverseFields : ReverseFingers.Valid u.aux (x.post.chain (!d)) u.faces S V u.G u.K := by
    simpa [SplicePost.chain,patched] using rep.fingers
  obtain ⟨built,reverse,core,sub,visits,two⟩ :=
    w.reverse_scan plan.phase entry gp ex fr checked.gap checked.second reverseFields images same
  obtain ⟨links,k,zs,ticks,res,prior,after,window,fresh,back,ledger,charge⟩ :=
    splice_scan plan.phase core visits rep.live
  rw [←(Spine.rows_read plan.slice.edit.window.live).1] at run
  exact ⟨⟨arg,image,src,built,links,k,zs,forward,reverse,ticks⟩,
    ⟨load_,run,ledger⟩,emit,images,sub,visits,res,prior,after,window,fresh,back,cost,one,two,charge⟩

end Direct

end DCH.Merger.Physical.PaperReplace

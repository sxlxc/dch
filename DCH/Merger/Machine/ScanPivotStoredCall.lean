module

public import DCH.Merger.Machine.ScanPivotStored
public import DCH.Merger.Machine.ReplaceDirectStep
import Mathlib.Tactic

/-! The actual contact trace uses the same edge tapes, routing data, source packets, retained slot list and final archive as the direct replacement. Reading accepted candidate tags only needs the stable locator field at the leaf. -/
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

variable {witness : Interpretation v}
local notation "slab_" => Interpretation.slab witness
local notation "data_" => Interpretation.storage witness
local notation "path_" => Interpretation.guide witness
local notation "interprets_" => Interpretation.Valid witness

variable {t : ContactTrace v p L}
local notation "sl_" => Interpretation.slab (ContactTrace.entry t)
local notation "store_" => Interpretation.storage (ContactTrace.entry t)
local notation "guide_" => Interpretation.guide (ContactTrace.entry t)
local notation "left_" => Switch.Lane.ports (Model.moving v)
local notation "right_" => Switch.Lane.ports (Model.fixed v)
local notation "edge_" => CutStore.edge (Switch.Lane.store (Model.moving v))
local notation "cuts_" => Switch.Lane.store (Model.fixed v)
local notation "fixed_" => Switch.Lane.tags (Model.fixed v)
local notation "out_" => ContactTrace.result t lo hi
local notation "addr_" => Model.loc v p
local notation "checked_" => Outcome.Checked (ContactTrace.finish t) store_ addr_ lo hi reuse csp
local notation "done_" => Installed (ContactTrace.write t) (ContactTrace.finish t) store_
  edge_ cuts_ fixed_ (Stations.Guide.contacts guide_) right_


open EqualityIndex.Pivot.Shared.Incremental


variable {before after ticks : ℕ}

def Model.Indexed (w : Model I d X) := Slots w.table w.arc.main.slots

private theorem router_slots {f : Spine.Leads} {g : Links.Store} {d : Bool} {arr : Array ℕ}
    {l r : Links.Ref} {input : StationInput}
    (found : (f.load g d arr l r lo hi).ret=some input) : input.route.slots=arr := by
  simp only [Spine.Leads.load,TimeM.ret_bind] at found
  split at found
  · split at found
    · simp only [TimeM.ret_bind,TimeM.ret_pure] at found
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp found
      rfl
    · contradiction
  · contradiction

def ContactTrace.Linked (t : ContactTrace v p L) (ticks before after : ℕ) :=
  PacketRun (Pivot.Shared.Exact.separators v.table.data.size) (stored v.table v.loc)
    t.scans.input.route t.entry.slab.sta t.plan.clip.renew.out.tape t.entry.slab.base t.entry.slab.valid
    t.plan.slice.edit t.plan.array t.scans.input.head t.scans.input.seeds t.plan.phase.raw t.scans.src ticks before after

theorem ContactTrace.linked (run : t.Runs handle lo hi reuse)
    (written : done_) (held : v.Indexed before) :
    ∃ticks after,t.Linked ticks before after ∧ t.next.Indexed after ∧
      ticks+after≤before+6000*t.scans.forward := by
  have old := run.update.phases.front
  rw [(Spine.rows_read _).1] at old
  have slots : t.scans.input.route.slots=(UpperChain S).toArray.map v.loc :=
    router_slots run.update.phases.load
  obtain ⟨k,n,work,fee⟩ := packet t.plan.slice.edit (Pivot.stream_iff.mp old)
    (Pivot.Shared.Exact.ranked _) (Pivot.Shared.Exact.separators _) (stored_resident slots) held
  refine ⟨k,n,work,?_,fee⟩
  change Slots v.table t.write.archive.main.slots n
  rw [written.aligned.same.forward]
  exact work.book

theorem ContactTrace.front_le (t : ContactTrace v p L) (lo hi : Point) :
    t.scans.forward ≤ (t.result lo hi).time := by
  change t.scans.forward ≤ t.work lo hi
  unfold work Outcome.work
  omega

theorem QuietTrace.indexed {q : QuietTrace v p L lo hi} (held : v.Indexed before) :
    q.next.Indexed before := by
  change Slots v.table (q.edit.sites v.arc.main).slots before
  rw [q.edit.slots]
  exact held

end Direct
end DCH.Merger.Physical.PaperReplace

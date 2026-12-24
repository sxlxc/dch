module

public import DCH.Merger.Machine.ScanPivotDynamicResident
import Mathlib.Tactic

/-! Read the charged reverse scan once. The cursor charge for fresh interior roots and the time reserved for the two open margins are disjoint entries of its ledger. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open EqualityIndex Publish Overlay Reestablish ReversePatch
variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
  {reuse : Point → Option ℕ} {csp handle : ℕ}
  {X : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
  {t : ContactTrace v p L} {book : List Ordinary.Descriptor} {before k u : ℕ}



open Ordinary

theorem plain_interior {S T : Finset Point} {K : Finset Shortcut}
    {tab : CandidateTable T} {bs : List (HeldSegment S K tab)}
    {fetch : ReadCross} {a b : ColumnArray (UpperChain T)} {ps : List SourcePacket} {time : ℕ}
    (run : ProcessCore K S tab fetch a ps b bs time) : Plain (flat bs) := by
  induction run with
  | done => exact fun _ h => by cases h
  | forward _ _ _ ih => exact ih
  | reverse _ _ _ _ _ _ _ _ _ _ seg one _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,kept,_⟩ := one
    rw [flat_cons]
    exact combine_plain (plain_cells kept) ih

theorem inventoried (prior : v.Valid) (legal : LegalReplace I d p L) (gone : p∉L)
    (step : v.Step (v.loc p) L reuse csp (v.finish (v.loc p) L reuse (t.result lo hi)))
    (after : t.next.Valid) (run : t.Runs (v.loc p) lo hi reuse)
    (phase : t.finish.Checked t.entry.storage (v.loc p) lo hi reuse csp) :
    ∃bs book k u amount, Central t reuse bs book k u ∧
      Certified t.next.source.heap (layout t.next d) t.next.other (flattened bs) book u ∧
      (let fetch := t.entry.slab.aux.reader t.start.v.heap d
       let tip := boundaryPackets fetch t.plan.slice.i.point t.plan.slice.j.point t.scans.src.bands
       Spine.Output t.start.post.view (t.entry.slab.aux.guard t.entry.slab.faces)
         t.plan.slice.i.point t.plan.slice.j.point v.arc.rev.blocks tip.ret.1 tip.ret.2 bs
         t.scans.built amount t.scans.emitted) ∧
      k+u+20068*amount≤10*(L.length+2)+20068*t.scans.reverse := by
  obtain ⟨fr⟩ := phase.repair.fringe
  obtain ⟨_,_,edit⟩ := step.candidates prior legal gone
  have frame : Registers v t.next (v.loc p) t.start.post.view reuse :=
    registers fr.edit fr.left fr.right prior after (by
      rw [t.start.post.old,t.start.post.fresh]
      exact edit)
  obtain ⟨_,_,_,_,⟨_,_,pass_,rfl⟩,entry,cost,_⟩ := run.update.phases.ledger
  obtain ⟨_,_,_,trace,roots,fee⟩ := interior (Junction.stored after).2 pass_
  refine ⟨_,_,_,_,_,⟨frame,_,_,_,trace,entry,cost⟩,
    certify roots ((congrArg Plain (flat_keys _)).mpr (plain_interior pass_)),entry,?_⟩
  have size : (t.start.post.valid.packetArray t.start.back).keys.size=t.start.post.view.patch.length :=
    by simp [SpliceView.Valid.packetArray,ColumnArray.window,SplitArraySpec.size]
  have more := t.start.post.view.patch_length
  rw [t.start.post.fresh] at more
  omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction

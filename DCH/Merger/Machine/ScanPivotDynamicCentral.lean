module

public import DCH.Merger.Machine.ScanPivotDynamicRegisters
import Mathlib.Tactic

/-! The same reverse ledger supplies every interior search, its source array and its elapsed time. Entry cursors are obtained from the two predecessor and successor registers of SourceRun. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open EqualityIndex Overlay Reestablish ReversePatch
variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
  {reuse : Point → Option ℕ} {csp handle : ℕ}
  {X : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
  {t : ContactTrace v p L} {book : List Ordinary.Descriptor} {before k u : ℕ}



open Ordinary
def Central (t : ContactTrace v p L) (reuse : Point → Option ℕ)
    (bs : List (HeldSegment (I.side (!d)).toFinset v.K t.next.other))
    (book : List Descriptor) (k u : ℕ) :=
  let array := t.start.post.valid.packetArray t.start.back
  let fetch := t.entry.slab.aux.reader t.start.v.heap d
  let raw := corePackets t.scans.src.bands
  let low := t.plan.slice.i.point
  let high := t.plan.slice.j.point
  let tip := boundaryPackets fetch low high t.scans.src.bands
  let guard_ := t.entry.slab.aux.guard t.entry.slab.faces
  Registers v t.next (v.loc p) t.start.post.view reuse ∧
    ∃last_ ticks estimate,
      Interior t.next.source.heap t.next.loc (layout t.next d) v.K (I.side (!d)).toFinset
        t.next.other fetch array raw.ret last_ bs ticks book k u ∧
      Spine.Output t.start.post.view guard_ low high v.arc.rev.blocks tip.ret.1 tip.ret.2 bs
        t.scans.built estimate t.scans.emitted ∧
      t.scans.reverse=raw.time+ticks+(tip.time+estimate)

theorem central (prior : v.Valid) (legal : LegalReplace I d p L) (gone : p∉L)
    (step : v.Step (v.loc p) L reuse csp (v.finish (v.loc p) L reuse (t.result lo hi)))
    (after : t.next.Valid) (run : t.Runs (v.loc p) lo hi reuse)
    (phase : t.finish.Checked t.entry.storage (v.loc p) lo hi reuse csp) :
    ∃bs book k u, Central t reuse bs book k u ∧
      Anchored t.next.source.heap (layout t.next d) t.next.other (flattened bs) book u ∧
      k+u≤10*(L.length+2)+20068*t.scans.reverse := by
  obtain ⟨fr⟩ := phase.repair.fringe
  obtain ⟨_,_,edit⟩ := step.candidates prior legal gone
  have frame : Registers v t.next (v.loc p) t.start.post.view reuse :=
    registers fr.edit fr.left fr.right prior after (by
      rw [t.start.post.old,t.start.post.fresh]
      exact edit)
  obtain ⟨_,_,_,_,⟨_,_,pass_,rfl⟩,entry,cost,_⟩ := run.update.phases.ledger
  obtain ⟨_,_,_,trace,roots,fee⟩ := interior (Junction.stored after).2 pass_
  refine ⟨_,_,_,_,⟨frame,_,_,_,trace,entry,cost⟩,roots,?_⟩
  have size : (t.start.post.valid.packetArray t.start.back).keys.size=t.start.post.view.patch.length :=
    by simp [SpliceView.Valid.packetArray,ColumnArray.window,SplitArraySpec.size]
  have more := t.start.post.view.patch_length
  rw [t.start.post.fresh] at more
  omega

theorem Central.closed {bs : List (HeldSegment (I.side (!d)).toFinset v.K t.next.other)}
    (run : Central t reuse bs book k u)
    (low : inward t.start.post.view false t.plan.slice.i.point=false)
    (high : inward t.start.post.view true t.plan.slice.j.point=false) :
    bs=t.scans.built := by
  obtain ⟨_,_,_,_,_,output,_⟩ := run
  have eq := output.inner
  rw [low,high] at eq
  exact eq

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction

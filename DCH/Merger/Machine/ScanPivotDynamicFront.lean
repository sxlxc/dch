module

public import DCH.Merger.Machine.ScanPivotDynamicPatch
import Mathlib.Tactic

/-! Given the actual contact trace, its installed stream determines the complete forward book after the operation. All splitter queries are charged to the forward part of that same trace. -/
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



def Front (t : ContactTrace v p L) (book next : List Ordinary.Descriptor) (k u : ℕ) :=
  Ordinary.Packet v.source.heap v.loc (layout v (!d)) t.scans.input.route t.entry.slab.sta
    t.plan.clip.renew.out.tape t.entry.slab.base t.entry.slab.valid
    t.plan.slice.edit t.plan.array t.scans.input.head t.scans.input.seeds t.plan.phase.raw t.scans.src
    t.scans.forward book next k u

theorem front (prior : v.Valid) (after : t.next.Valid)
    (run : t.Runs handle lo hi reuse)
    (written : Installed t.write t.finish t.entry.storage v.moving.store.edge v.fixed.store v.fixed.tags
      t.entry.guide.contacts v.fixed.ports)
    (held : Ordinary.Fore v book before) :
    ∃next k u,Front t book next k u ∧ Ordinary.Fore t.next next u ∧
      k+u≤before+20068*t.scans.forward := by
  have old := run.update.phases.front
  rw [(Spine.rows_read _).1] at old
  have slots := Ordinary.Anchored.queue held
  rw [Ordinary.slot_keys] at slots
  obtain ⟨_,_,_,trace,saved,fee⟩ := Ordinary.packet t.plan.slice.edit (Pivot.stream_iff.mp old)
    (Junction.stored prior).1 slots
  refine ⟨_,_,_,trace,?_,fee⟩
  have mem := (Junction.stored after).1
  have src : layout t.next (!d)=layout v (!d) := by
    change (Creation.cells (!d) t.finish.image.A t.finish.image.B).map _=_
    rw [t.finish.cells,show t.start.post.chain (!d)=Creation.cells (!d) v.source.A v.source.B by cases d <;> rfl]
    rfl
  unfold Ordinary.Fore
  rw [src] at mem ⊢
  apply saved.install mem
  rw [Ordinary.slot_keys]
  change _=t.write.archive.main.slots
  rw [written.aligned.same.forward]

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction

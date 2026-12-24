module

public import DCH.Merger.Machine.ScanPivotDynamicDispatch
import Mathlib.Tactic

/-! Extract the reverse dispatch automatically from the direct contact trace. Plan fringe choices prove the two geometric contact inequalities, and the emitted spine ledger supplies the actual elapsed clock. -/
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

def Applied (t : ContactTrace v p L) (lo hi : Point) (reuse : Point → Option ℕ)
    (book : List Ordinary.Descriptor) (before k u : ℕ) :=
  let low := t.plan.slice.i.point
  let high := t.plan.slice.j.point
  let tip := boundaryPackets (t.entry.slab.aux.reader t.start.v.heap d) low high t.scans.src.bands
  Dispatch v (v.finish (v.loc p) L reuse (t.result lo hi)) t.start.post.view reuse
    book before (t.entry.slab.aux.guard t.entry.slab.faces) low high tip.ret.1 tip.ret.2 t.scans.built
    t.scans.emitted k u

theorem contact (prior : v.Valid) (legal : LegalReplace I d p L) (gone : p∉L)
    (step : v.Step (v.loc p) L reuse csp (v.finish (v.loc p) L reuse (t.result lo hi)))
    (after : t.next.Valid)
    (call : t.Runs (v.loc p) lo hi reuse)
    (phase : t.finish.Checked t.entry.storage (v.loc p) lo hi reuse csp)
    (rear : Ordinary.Rear v book before) :
    ∃k u,Applied t lo hi reuse book before k u ∧
      k+u≤before+160*L.length+106+20068*t.scans.reverse := by
  obtain ⟨fr⟩ := phase.repair.fringe
  have low : t.plan.slice.i.point.1<t.start.post.view.old.1 :=
    fr.first.bound (fr.edit.old_left_link fr.left).2.2.1
  have high : t.start.post.view.old.1<t.plan.slice.j.point.1 := by
    have bound := fr.last.bound (by
      simp only [GuardIndex.key,↓reduceIte,neg_lt_neg_iff]
      exact (fr.edit.old_right_link fr.right).2.2.1)
    simpa only [GuardIndex.key,↓reduceIte,neg_lt_neg_iff] using bound
  obtain ⟨_,_,_,_,_,entry,cost,_⟩ := call.update.phases.ledger
  have current : v.Step (v.loc t.start.post.view.old) t.start.post.view.fresh reuse csp
      (v.finish (v.loc p) L reuse (t.result lo hi)) := by
    rw [t.start.post.old,t.start.post.fresh]
    exact step
  obtain ⟨k,u,dispatch_,price⟩ := dispatch current prior after
    (by rw [t.start.post.old,t.start.post.fresh];exact legal)
    (by rw [t.start.post.old,t.start.post.fresh];exact gone)
    fr.edit fr.left fr.right low high rear entry
  rw [t.start.post.fresh] at price
  exact ⟨k,u,dispatch_,by omega⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction

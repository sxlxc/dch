module

public import DCH.Merger.Machine.ScanPivotDynamicRanks
import Mathlib.Tactic

/-! Restore all old blocks outside a closed patch. Their unchanged origins imply identical address windows before and after the splice. These two intervals and the actual interior descriptor output give the entire reverse book after installation. -/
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

def Closed (t : ContactTrace v p L) :=
  inward t.start.post.view false t.plan.slice.i.point=false ∧
    inward t.start.post.view true t.plan.slice.j.point=false

theorem restore {old : List Descriptor}
    (prior : v.Valid) (legal : LegalReplace I d p L) (gone : p∉L)
    (step : v.Step (v.loc p) L reuse csp (v.finish (v.loc p) L reuse (t.result lo hi)))
    (after : t.next.Valid)
    (phase : t.finish.Checked t.entry.storage (v.loc p) lo hi reuse csp)
    (written : Direct.Installed t.write t.finish t.entry.storage v.moving.store.edge v.fixed.store
      v.fixed.tags t.entry.guide.contacts v.fixed.ports)
    (closed : Closed t) (held : Rear v old before)
    (live : Anchored t.next.source.heap (layout t.next d) t.next.other (flattened t.scans.built) book u) :
    ∃a b c n,Rear t.next (a++(book++b)) n ∧ old=a++(c++b) ∧ n≤before+u ∧ u≤n := by
  obtain ⟨fr⟩ := phase.repair.fringe
  obtain ⟨_,_,_,_,_,_,_,_,_,_,located,_⟩ := phase.scans.visits
  obtain ⟨head,body,tail,order,pre,post,out,l,r⟩ := ranked located closed.1 closed.2
  obtain ⟨_,_,edit⟩ := step.candidates prior legal gone
  have frame : AddressFrame v t.start.post.view.old t.next := by
    rw [t.start.post.old]
    exact frame_of_edit edit prior after
  have first : t.plan.slice.i.point.1≤lo.1 := by simpa [inward,fr.left] using closed.1
  have last : hi.1≤t.plan.slice.j.point.1 := by simpa [inward,fr.right] using closed.2
  unfold Rear at held
  rw [rear_rows] at held
  change Anchored v.source.heap (layout v d) t.entry.slab.prevTab
    (flattened t.entry.slab.rev.blocks) old before at held
  rw [Ordinary.flattened,order,List.flatMap_append,List.flatMap_append] at held
  obtain ⟨a,_,i,_,low,more,rfl,rfl⟩ := held.separate
  obtain ⟨_,b,_,j,_,high,rfl,rfl⟩ := more.separate
  have left : Anchored t.next.source.heap (layout t.next d) t.next.other (flattened pre) a i :=
    Ordinary.blocks (before:=head.blocks) frame after fr.edit fr.left fr.right (by
      intro x mem
      have u := (sectors t.plan.slice.part.before head x mem).2.trans first
      exact ⟨false,x.cells.order.trans u,u⟩) l low
  have right : Anchored t.next.source.heap (layout t.next d) t.next.other (flattened post) b j :=
    Ordinary.blocks (before:=tail.blocks) frame after fr.edit fr.left fr.right (by
      intro x mem
      have u := last.trans (sectors t.plan.slice.part.after tail x mem).1
      exact ⟨true,u,u.trans x.cells.order⟩) r high
  have both := left.append (live.append right)
  refine ⟨a,b,_,i+(u+j),?_,rfl,by omega,by omega⟩
  unfold Rear
  rw [rear_rows]
  apply fixed (Junction.stored after).2 _ both
  change (flattened pre ++ (flattened t.scans.built ++ flattened post)).map Key =
    (flattened t.write.archive.rev.blocks).map Key
  rw [List.map_append,List.map_append,flat_keys,flat_keys,flat_keys,flat_keys]
  rw [written.aligned.same.reverse,out,flat_append,flat_append]

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction

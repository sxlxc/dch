module

public import DCH.Hull.ChartSlotGrovePointers
import Mathlib.Tactic

/-! The locator pass follows the public thread and writes only to distinct retained handles. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

theorem link_loop {s : Mem} {left : Option ℕ} (nodes : Pointers s.heap (s.reg 0) ids xs)
    (live : ∀a∈left.toList++xs,a∈s.heap.keys) (apart : ids.Disjoint (left.toList++xs))
    (prev : s.reg 33=name left) (guard_ : s.reg 3=.nil)
    (stop : s.reg 1=.nil) (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (flag : collecting s) :
    ∃u,linkLoop.Runs s u (stitchCost xs.length) s.size ∧
      footStep.exec u=some {u with heap:=applyEdits s.heap (stitch left none xs)} ∧
      u.reg 2=s.reg 2 := by
  induction xs generalizing s left ids with
  | nil =>
    generalize cur : s.reg 0=w at nodes
    cases nodes with | nil =>
      have no : (Comparison.less 19 18).target s=some false := by
        simp [Comparison.target,zero,show s.reg 18=.scalar 0 by simpa [collecting,cur,stop] using flag]
      refine ⟨s,by simpa [stitchCost,linkLoop] using
        (Routine.while_done (reg:=5) (body:=takeRow.code 5) no),?_,rfl⟩
      apply foot_exec (r:=none) prev guard_ nul
      · intro a ha;exact live a (List.mem_append_left _ (Option.mem_toList.mpr ha))
      · simp
  | cons p xs ih =>
    generalize atAddr : s.reg 0=w at nodes
    cases nodes with
    | @cons i _ tail ns _ data_ next rest =>
      have cur : s.reg 0=.ptr i := atAddr
      have pLive : p∈s.heap.keys := live p (by simp)
      have lLive (a) (hi : a∈left) := live a (List.mem_append_left _ (Option.mem_toList.mpr hi))
      have go : (Comparison.less 19 18).target s=some true := by
        norm_num [Comparison.target,zero,show s.reg 18=.scalar 1 by simpa [collecting,cur,stop] using flag]
      obtain ⟨t,ev,heap,nxt,newPrev,ready,save⟩ := takeRow_exec cur data_ next prev nul stop pLive lLive
      have tail' : Pointers t.heap (t.reg 0) ns xs := by
        rw [nxt,heap]
        apply rest.frame
        intro a ha
        apply outside
        intro e he mem
        apply apart (.tail i ha)
        rcases List.mem_cons.mp he with rfl | more
        · exact List.mem_append_left _ (Option.mem_toList.mpr mem)
        rcases List.mem_cons.mp more with rfl | one
        · exact List.mem_append_right _ (List.mem_cons.mpr (.inl (Option.some.inj mem).symm))
        obtain rfl := List.mem_singleton.mp one
        exact List.mem_append_right _ (List.mem_cons.mpr (.inl (Option.some.inj mem).symm))
      have frame (k : Reg) (a : k≠0) (b : k≠18) (c : k≠33) (d : k≠34) := save k a b c d
      obtain ⟨u,last,finished,held⟩ := ih (left:=some p) tail'
        (fun a ha => by rw [heap,edits_keys];exact live a (List.mem_append_right _ ha))
        (fun _ ha hb => apart (.tail i ha) (List.mem_append_right _ hb)) newPrev
        ((frame 3 (by decide) (by decide) (by decide) (by decide)).trans guard_)
        ((frame 1 (by decide) (by decide) (by decide) (by decide)).trans stop)
        ((frame 5 (by decide) (by decide) (by decide) (by decide)).trans nul)
        ((frame 19 (by decide) (by decide) (by decide) (by decide)).trans zero) ready
      have ⟨body,size⟩ := takeRow.sound 5 ev
      refine ⟨u,(Routine.while_step go body last).mono ?_ (by simp [size]),?_,
        held.trans (frame 2 (by decide) (by decide) (by decide) (by decide))⟩
      · have price : takeRow.cost=rowStep.cost := rfl
        simp [stitchCost,Nat.add_mul,price];omega
      · simpa [heap,stitch,applyEdits,List.foldl_append] using finished

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare

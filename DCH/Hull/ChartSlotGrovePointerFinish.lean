module

public import DCH.Hull.ChartSlotGrovePointerStart
import Mathlib.Tactic

/-! The bridge marks and doubled links agree with publicFields on the same heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

theorem thread_second (I : Inputs) (loc : Point → ℕ) (s : Mem)
    (owns : Membership h I loc) (nd : (I.visible.map loc).Nodup)
    (live : ∀a∈I.visible.map loc,a∈h.keys)
    (eq : s.heap=applyEdits h (stitch none none (I.visible.map loc)))
    (ns : Pointers s.heap (s.reg 2) ids (I.visible.map loc)) :
    ∃t,placeIncoming.Runs s t (enterMark.cost+1+markCost I.visible.length) s.size ∧
      t.heap=publicFields h I loc ∧ Incoming t.heap I loc ∧
      Doubly t.heap (I.visible.map loc) ∧
      ∀q∈I.visible,FingerTree.Code.read t.heap (loc q) 2=some (.ptr (loc q)) := by
  have mem : Membership s.heap I loc := by
    intro q hq d
    obtain ⟨w,rd,iff⟩ := owns q hq d
    refine ⟨w,?_,iff⟩
    rw [eq,stitch_frame _ _ _ _ _ _ (by cases d <;> simp [SharedHandle.side])
      (by cases d <;> simp [SharedHandle.side]) (by cases d <;> simp [SharedHandle.side])]
    exact rd
  obtain ⟨dbl,flag⟩ := stitch_initial h _ nd live
  rw [←eq] at dbl flag
  obtain ⟨t,run,end_,inc,links,_⟩ := placeIncoming_runs mem dbl ns nd
    (fun _ hq => by rw [eq,edits_keys];exact live _ (List.mem_map_of_mem hq))
  have price : readFirst.cost=enterMark.cost := rfl
  rw [price] at run
  refine ⟨t,run,by rw [end_,eq];rfl,inc,links,?_⟩
  intro q hq
  rw [end_]
  exact (mark_frame _ _ _ _ _ _ _ (.inr (by decide))).trans (flag _ (List.mem_map_of_mem hq))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare

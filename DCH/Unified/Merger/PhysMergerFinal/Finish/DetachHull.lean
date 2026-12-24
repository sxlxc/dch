module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Detach
import Mathlib.Tactic

/-! Read the pivot address through the retained predecessor exactly once on a leader switch. The bootstrap register bank for the hull traversal is restored. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Hull (Field)
variable {x : Data} {jump : Bypasses} {s : Store 8 10} {h f g : Heap} {i n : ℕ}
  {flip : Bool} {r : Row}

def unhook : Step 32 10 := .seqList [.read 0 9 4,.write 4 8 8,.write 4 9 8,.clear 4]
def detachHull (flip : Bool) : Routine 32 10 :=
  if flip then unhook.toRoutine 8 else .skip _ _

theorem detachHull_runs {z : Hull.Window} (zs : List Job)
    (input : flip = true → Field h z.pre 9 (.ptr i) ∧ i ∈ h) :
    (detachHull flip).Runs ⟨hullArgs z zs,h⟩ ⟨hullArgs z zs,detached flip i h⟩ 7 h.keys.card := by
  cases flip
  · exact (Routine.skip_runs _).mono (by decide) le_rfl
  obtain ⟨⟨q,read,ptr⟩,live⟩ := input rfl
  obtain ⟨w,lk⟩ := Finmap.mem_iff.mp live
  have pre : hullArgs z zs 0 = .ptr z.pre := rfl
  have zero : hullArgs z zs 8 = .nil := rfl
  have empty : hullArgs z zs 4 = .nil := rfl
  have eq : Function.update (hullArgs z zs) 4 .nil = hullArgs z zs := by
    exact empty ▸ Function.update_eq_self _ _
  have ev : unhook.exec ⟨hullArgs z zs,h⟩ =
      some ⟨hullArgs z zs,detached true i h⟩ := by
    simp +decide [unhook,Step.seqList,Step.exec,pre,read,ptr,lk,zero,Store.put,detached,
      updField,eq]
  exact (Step.sound _ _ ev).1

end DCH.Unified.Merger.PhysMergerFinal.Finish

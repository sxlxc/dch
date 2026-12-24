module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinWipe
import Mathlib.Tactic

/-! The physical shortcut rows identify their two guards even before the refresh walk. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinCourse
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}


theorem entry_right (pair : Consecutive (x.lane d) u v)
    (guard : DisjointCore.Bracket (x.lane d) c a b)
    (stop : Ends.leave c.addr u v) : v = b := by
  obtain ⟨_,ord,run⟩ := guard.run.exists
  have low := ((run _ pair.mem.1).mp stop.2).1
  have high := ((run _ pair.mem.1).mp stop.2).2
  obtain ⟨l,k,split⟩ := pair
  have hb := guard.right
  rw [split] at ord hb
  rcases List.mem_append.mp hb with m|m
  · exact (high.not_ge ((List.pairwise_append.mp ord).2.2 _ m u List.mem_cons_self).le).elim
  rcases List.mem_cons.mp m with rfl|m
  · exact (lt_irrefl _ high).elim
  rcases List.mem_cons.mp m with rfl|m
  · rfl
  obtain ⟨left,right⟩ := List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1
  have hit := (run v (by simp [split])).mpr
    ⟨low.trans (left _ List.mem_cons_self),(List.pairwise_cons.mp right).1 _ m⟩
  exact (stop.1 (stop.2.trans hit.symm)).elim

theorem unique (first : DisjointCore.Bracket (x.lane d) c a b)
    (second : DisjointCore.Bracket (x.lane d) c u v) : a = u ∧ b = v := by
  obtain ⟨_,ord,run⟩ := first.run.exists
  obtain ⟨_,l,e⟩ := Ends.enter_of ord first.left first.neLeft run first.nonempty
  obtain ⟨_,r,f⟩ := Ends.leave_of ord first.right first.neRight run first.nonempty
  exact ⟨entry_left l second e,entry_right r second f⟩

theorem endpoints (ends : CutEndpoints x h) : CutFrame x d vs h := by
  intro c m a b br row lk
  obtain ⟨l,r,stored,_,read,left,right⟩ := ends d _ m
  obtain ⟨rfl,rfl⟩ := unique br stored
  cases Option.some.inj (lk.symm.trans read)
  exact ⟨fun _ => left,fun _ => right⟩

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish

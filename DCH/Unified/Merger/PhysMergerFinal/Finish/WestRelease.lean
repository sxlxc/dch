module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.WestThin
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Stationary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open TwoPhaseEngine
namespace Excursion
open Cursor
variable {x y : Data} {d : Bool} {h : Heap} {v w a b : Loc} {c : Cut} {n : ℕ}
  {pre post mid raw : List Loc} {mask_ : Loc → Bool}

open DisjointCoreCreate
/-- Only the two vertices identified by the tip detector can lose their
shortcut mark at this stage. -/
def release (t : Tip.Register) (v : Loc) :=
  (∃ i, t 0 = Word.ptr i ∧ v.shortcut = some i) ∧ t 1 = Word.ptr v.addr

def tags (l r : Tip.Register) : Relabel.Links :=
  ⟨fun _ => none,fun v => if release l v ∨ release r v then none else v.shortcut⟩

theorem keep {root I J K G u side flip p xs h f s out}
    {job : Start.Work root I J K G u side flip p xs h f s out} {ls rs : Tip.Register}
    (l : Stationary.Assessed job false ls) (r : Stationary.Assessed job true rs) (v : Loc) :
    (Relabel.loc (tags ls rs) v).shortcut = v.shortcut := by
  simp [Relabel.loc,tags,release,l.zero,r.zero]

def near (l r : Tip.Register) (v : Loc) :=
  decide (Word.ptr v.addr ∈ [l 1,r 1])

theorem original {l r : Tip.Register} (off : near l r v = false) :
    (Relabel.loc (tags l r) v).shortcut = v.shortcut := by
  simp [near] at off
  have z : ¬ (release l v ∨ release r v) := by
    rintro (h|h)
    · exact off.1 h.2.symm
    exact off.2 h.2.symm
  simp only [Relabel.loc,tags,ite_eq_right z]

theorem near_length {vs : List Loc} (unique : (vs.map Loc.addr).Nodup) (l r : Tip.Register) :
    (vs.filter (near l r)).length ≤ 2 := by
  have nd := unique.sublist ((List.filter_sublist (p:=near l r) (l:=vs)).map Loc.addr)
  have nd' := nd.map (show Function.Injective Word.ptr from fun _ _ h => Word.ptr.inj h)
  have sub : (((vs.filter (near l r)).map Loc.addr).map Word.ptr) ⊆ [l 1,r 1] := by
    intro i m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mu
    exact of_decide_eq_true (List.mem_filter.mp mz).2
  simpa using nd'.length_le_of_subset sub

theorem exceptions (unique : ((x.lane d).map Loc.addr).Nodup) (l r : Tip.Register)
    (quiet : ∀ u v, Bridge.Consecutive (x.lane d) u v →
      (Relabel.loc (tags l r) u).shortcut = (Relabel.loc (tags l r) v).shortcut →
      (Relabel.loc (tags l r) v).shortcut ≠ none → mask_ v = false) :
    Exceptions x d mask_ 2 := by
  intro c _
  refine ⟨near l r,near_length unique l r,?_⟩
  intro pre u v tail p hit tagged before after_
  apply quiet u v ⟨_,_,p⟩
  · rw [original before,original after_,hit,tagged]
  rw [original after_,tagged]
  exact nofun

end Excursion

end DCH.Unified.Merger.PhysMergerFinal.Finish

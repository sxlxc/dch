module

public import DCH.IntervalTree.HomePopulation
import Mathlib.Tactic

/-! A root split is the only way to increase the height of the endpoint
tree. The extra occupancy of all-real chunks can be charged at most once
at each height, including when large promotions insert many endpoints. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree
variable {α : Type*}

def Path.totalHeight {g h} : Path α g h → ℕ
  | .top (h := h) _ _ _ => h+1
  | .up _ _ _ outer => outer.totalHeight

theorem close_height {g h} (p : Path α g h) (t : Tree α g h) :
    (p.close t).height = p.totalHeight := by
  induction p with
  | top => rfl
  | up l r deg outer ih => exact ih _

theorem Path.taller {g h} (p : Path α g h) : h < p.totalHeight := by
  induction p with
  | top => exact Nat.lt_succ_self _
  | up l r deg outer ih => exact (Nat.lt_succ_self _).trans ih

theorem insertPair_height {g h} (hg : 2 ≤ g) (p : Path α g h) (a b : Tree α g h) :
    let res := insertPair hg p a b
    p.totalHeight ≤ res.tree.height ∧
    (p.totalHeight ∈ res.splitHeights → p.totalHeight < res.tree.height) := by
  induction p with
  | top l r deg =>
    rw [insertPair]; dsimp only; split
    · simp [Path.totalHeight,Root.height]
    · simp [Path.totalHeight,Root.height]
  | up l r deg outer ih =>
    rw [insertPair]; dsimp only; split
    · refine ⟨?_,by simp⟩
      exact (close_height outer _).ge
    · have above := outer.taller
      obtain ⟨le,strict⟩ := ih _ _
      refine ⟨le,?_⟩
      intro atRoot
      rcases List.mem_cons.mp atRoot with eq|member
      · change outer.totalHeight = _ at eq
        omega
      · exact strict member

theorem Insert.root_budget {g hg} {s t : Root α g} {log} (i : Insert hg s t log) :
    s.height + (if s.height ∈ log then 1 else 0) ≤ t.height := by
  cases i with
  | neighbor p x y right =>
    rw [close_height p (h := 0) (x : Tree α g 0)]
    have info := insertPair_height hg p (h := 0) (if right then x else y) (if right then y else x)
    let res := insertPair hg p (h := 0) (if right then x else y) (if right then y else x)
    change p.totalHeight + (if p.totalHeight ∈ res.splitHeights then 1 else 0) ≤ res.tree.height
    change p.totalHeight ≤ res.tree.height ∧ (p.totalHeight ∈ res.splitHeights → _) at info
    by_cases hit : p.totalHeight ∈ res.splitHeights
    · have strict : p.totalHeight < res.tree.height := info.2 hit
      simpa [hit] using strict
    · simpa [hit] using info.1
  | _ => simp [Root.height]

def rootSplitCount {g} (hg : 2 ≤ g) : List ℝ → ℕ
  | [] => 0
  | x::xs =>
    let t := (runKeys hg xs).1
    let insert := insertKey hg x t
    rootSplitCount hg xs + (if t.height ∈ insert.splitHeights then 1 else 0)

theorem rootSplitCount_le {g} (hg : 2 ≤ g) (xs : List ℝ) :
    rootSplitCount hg xs ≤ (runKeys hg xs).1.height := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have step := (insertKey_step hg (runKeys hg xs).1 x).root_budget
    unfold rootSplitCount; dsimp only
    change _ ≤ (insertKey hg x (runKeys hg xs).1).tree.height
    omega

theorem root_unbounded_work {g} (hg : 2 ≤ g) (xs : List ℝ) (blocks chunk : ℕ) :
    rootSplitCount hg xs*(blocks*chunk) ≤ (Nat.log g xs.length+1)*(blocks*chunk) := by
  apply Nat.mul_le_mul_right
  exact (rootSplitCount_le hg xs).trans (((runKeys hg xs).1.height_bound hg).trans
    (Nat.add_le_add_right (Nat.log_mono_right (split_leaf_count hg xs)) 1))

end DCH.IntervalTree.BTree

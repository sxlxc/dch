module

public import DCH.IntervalTree.SplitHistory
import all DCH.IntervalTree.SplitJournal
import Mathlib.Tactic

/-! Charge every addressed split to a change in the weight of the current tree. A root split also increases the height, which pays for the block visits. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance.SplitCredit
open BTree Kinetic
open scoped Classical
variable {g h b j : ℕ}

def weight (g h b : ℕ) (t : Cached.Root) :=
  65537*t.reserve (splitPrice g h)+t.height*(b*(2*(2*h)))

theorem charge (hg : 2≤g) (pos : 0<h) (b : ℕ) (s : Addressed.State)
    (v : s.Valid g) (x : ℝ) :
    let step := (Addressed.add g x s).ret
    (step.2.map (splitUnits g h b (RootAddr s.root))).sum + weight g h b s.root.forget ≤
      weight g h b step.1.root.forget := by
  obtain ⟨sim,eq,_⟩ := Addressed.add_sim g x s
  have ev := congrArg (fun a => (a.map (splitPrice g h)).sum) eq
  simp only [List.map_map,Function.comp_def] at ev
  have inner := Cached.Root.step_reserve hg h x s.root.forget v.1
  rw [←sim,←ev] at inner
  have kids := Nat.mul_le_mul_left 65537 inner
  have root := Nat.mul_le_mul_right (b*(2*(2*h))) (root_grows s v x)
  rw [Nat.add_mul] at root
  rw [Nat.mul_add] at kids
  have total := units_bound hg pos b (RootAddr s.root) _ (Addressed.add_positive g x s)
  dsimp only [weight]
  omega

theorem weight_limit (hg : 2≤g) (t : Cached.Root) (valid : t.Valid g) :
    weight g h b t ≤ 65537*(t.keys.length*(14*h+2))+t.height*(b*(2*(2*h))) :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Cached.Root.reserve_bound hg h t valid)) _

end DCH.IntervalTree.Maintenance.SplitCredit

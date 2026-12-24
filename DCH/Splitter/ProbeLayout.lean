module

public import DCH.Splitter.ProbeWalk
import Mathlib.Tactic

/-! Represent the exponential and bisection stages as a search tree over boundaries. The rank interval in this specification is half-open. A node consumes one or two boundaries and the children partition the rest. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


def Node.cells : Node α → ℕ
  | .empty => 0
  | .turn _ left right => 1+left.cells+right.cells
  | .expand _ _ left center right => 1+left.cells+center.cells+right.cells

/-- A description of the resident tree, independent of the coloring. Zero
stride describes a bisection. The two probes coincide in a final one-sided
expansion with no remaining right interval. -/
def layout (row : ℕ → α) (lo stop stride : ℕ) : Node α :=
  if lo<stop then
    if stride=0 then
      let j := lo+(stop-1-lo)/2
      .turn (neighbors row j) (layout row lo j 0) (layout row (j+1) stop 0)
    else
      let j := min (stop-1) (lo+stride-1)
      let t := min (stop-1) (max (j+1) (stop-stride))
      .expand (neighbors row j) (neighbors row t) (layout row lo j 0)
        (layout row (j+1) t (2*stride)) (layout row (t+1) stop 0)
  else .empty
termination_by stop-lo
decreasing_by all_goals omega

theorem layout_cells (row : ℕ → α) (lo stop stride : ℕ) :
    (layout row lo stop stride).cells≤stop-lo := by
  rw [layout]
  split
  · split
    · let j := lo+(stop-1-lo)/2
      have a := layout_cells row lo j 0
      have b := layout_cells row (j+1) stop 0
      rw [Node.cells]
      unfold j at a b
      omega
    · let j := min (stop-1) (lo+stride-1)
      let t := min (stop-1) (max (j+1) (stop-stride))
      have a := layout_cells row lo j 0
      have b := layout_cells row (j+1) t (2*stride)
      have c := layout_cells row (t+1) stop 0
      rw [Node.cells]
      dsimp only [t,j] at a b c
      omega
  · exact Nat.zero_le _
termination_by stop-lo
decreasing_by all_goals omega

def atState (row : ℕ → α) : State c → Node α
  | .grow lo hi stride .. => layout row lo (hi+1) stride
  | .narrow lo hi .. => layout row lo (hi+1) 0

theorem linear (row : ℕ → α) (s : State c) : (atState row s).cells≤n+1 := by
  cases s with
  | grow lo hi z _ v =>
    exact (layout_cells row lo _ z).trans ((Nat.sub_le ..).trans (Nat.succ_le_succ v.bounded))
  | narrow lo hi _ _ v =>
    exact (layout_cells row lo _ 0).trans ((Nat.sub_le ..).trans (Nat.succ_le_succ v.bounded))

theorem resume (row : ℕ → α) (s : State c) (shrink : c.Shrinks d) :
    atState row (s.shrink shrink)=atState row s := by cases s <;> rfl

end DCH.OracleArray.ProbeTree

module
public import DCH.Unified.Merger.SpineFront.SpliceRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList
def abscissa (τ : Params) (v : Loc) := (v.eval τ).1
def high (τ : Params) (k : Shortcut) (v : Loc) := k.height (abscissa τ v) < (v.eval τ).2

variable {τ : Params} {k : Shortcut} {T : Finset Point} {vs : List Loc} {a b : Loc}

def Fence (τ : Params) (k : Shortcut) (vs : List Loc) (a : Loc) (less : ℝ → ℝ → Prop) :=
  k.height (abscissa τ a) = (a.eval τ).2 ∨
  ∃ w ∈ vs, less (abscissa τ a) (abscissa τ w) ∧ high τ k w ∧
    ∀ v ∈ vs, less (abscissa τ a) (abscissa τ v) → less (abscissa τ v) (abscissa τ w) → high τ k v

theorem fence_interval (vert : ∀ v ∈ vs, v.eval τ ∈ upperVertices T)
    (ma : a ∈ vs) (mb : b ∈ vs) (na : ¬high τ k a) (nb : ¬high τ k b)
    (middle : ∃ w ∈ vs, abscissa τ a < abscissa τ w ∧ abscissa τ w < abscissa τ b ∧ high τ k w)
    (left : Fence τ k vs a (· < ·)) (right : Fence τ k vs b (· > ·)) (v : Loc) (mv : v ∈ vs) :
    high τ k v ↔ abscissa τ v ∈ Set.Ioo (abscissa τ a) (abscissa τ b) := by
  let weak (q : Loc) := k.height (abscissa τ q) ≤ (q.eval τ).2
  have between {x y z} (mx : x ∈ vs) (my : y ∈ vs) (mz : z ∈ vs)
      (xz : abscissa τ x < abscissa τ z) (zy : abscissa τ z < abscissa τ y)
      (wx : weak x) (wy : weak y) : high τ k z :=
    SpliceView.above_intermediate k xz zy (vert _ mx).1 (vert _ my).1 (vert _ mz) wx wy
  have same {z} (mz : z ∈ vs) (eq : abscissa τ v = abscissa τ z) (h : high τ k v) :
      high τ k z := by
    unfold high abscissa at *
    rw [←upperVertex_x_injective (vert _ mv) (vert _ mz) eq]
    exact h
  constructor
  · intro hit
    have le : weak v := le_of_lt hit
    obtain ⟨w,mw,aw,wb,hw⟩ := middle
    constructor
    · by_contra! bad
      have lt := lt_of_le_of_ne bad (fun e => na (same ma e hit))
      exact na (between mv mw ma lt aw le (le_of_lt hw))
    by_contra! bad
    have lt := lt_of_le_of_ne bad (fun e => nb (same mb e.symm hit))
    exact nb (between mw mv mb wb lt (le_of_lt hw) le)
  rintro ⟨av,vb⟩
  by_contra off
  have west : ∃ w ∈ vs, abscissa τ w < abscissa τ v ∧ weak w := by
    rcases left with l|⟨w,mw,_,hw,gap⟩
    · exact ⟨_,ma,av,l.le⟩
    rcases lt_trichotomy (abscissa τ w) (abscissa τ v) with lt|eq|gt
    · exact ⟨_,mw,lt,le_of_lt hw⟩
    · unfold high abscissa at hw off
      rw [upperVertex_x_injective (vert _ mw) (vert _ mv) eq] at hw
      contradiction
    exact (off (gap _ mv av gt)).elim
  obtain ⟨x,mx,xv,wx⟩ := west
  rcases right with r|⟨w,mw,_,hw,gap⟩
  · exact off (between mx mb mv xv vb wx r.le)
  rcases lt_trichotomy (abscissa τ v) (abscissa τ w) with lt|eq|gt
  · exact off (between mx mw mv xv lt wx (le_of_lt hw))
  · unfold high abscissa at hw off
    rw [←upperVertex_x_injective (vert _ mv) (vert _ mw) eq] at hw
    contradiction
  exact off (gap _ mv vb gt)

end DCH.Unified.Merger.SpineFront

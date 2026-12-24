module
public import DCH.Unified.Merger.PhysMergerFinal.Border.SpineInterval
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineCore.Init SpineCore.Init.Axis SpineCore.Init.Cross TwoPhaseEngine
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Sequence
variable {x y : Data} {τ : Params} {I A : Inputs} {c : Columns}
  {d e f : Bool} {a b : ℝ} {z : SiteData} {us vs xs ys zs : List SiteData}
  {rows : List (Bool × SiteData)}

variable {g : SiteData → SiteData} {k : Columns} {l r : ℝ}

def Preserved (c k : Columns) (g : SiteData → SiteData) (xs : List SiteData) :=
  ∀ z ∈ xs, k.lo (g z) = c.lo z ∧ k.hi (g z) = c.hi z

theorem reindex (it : Interval c a b xs) (stable : Preserved c k g xs) :
    Interval k a b (xs.map g) := by
  induction it with
  | done => exact .done
  | step eq _ ih =>
    obtain ⟨lo,hi⟩ := stable _ List.mem_cons_self
    refine .step (lo.trans eq) ?_
    rw [hi]
    exact ih (fun z m => stable z (.tail _ m))

theorem split (it : Interval c a b (xs ++ ys)) :
    ∃ t, Interval c a t xs ∧ Interval c t b ys := by
  induction xs generalizing a with
  | nil => exact ⟨_,.done,it⟩
  | cons z xs ih =>
    cases it with
    | step eq tail =>
      obtain ⟨t,h,j⟩ := ih tail
      exact ⟨t,.step eq h,j⟩

theorem same_end (one : Interval c a b xs) (two : Interval c l r xs)
    (ne : xs ≠ []) : a = l ∧ b = r := by
  have last {zs : List SiteData} {t q s} (u : Interval c t q zs) (v : Interval c t s zs) :
      q = s := by
    induction u with
    | done => cases v;rfl
    | step _ _ ih => cases v with | step _ tail => exact ih tail
  cases one with
  | done => contradiction
  | step eq tail =>
    cases two with
    | step eq' tail' => exact ⟨eq.symm.trans eq',last tail tail'⟩

theorem glue (one : Interval c a b xs) (two : Interval c b r ys) :
    Interval c a r (xs ++ ys) := by
  induction one with
  | done => exact two
  | step eq _ ih => exact .step eq (ih two)

theorem forget (tiles : Tiles c a b xs) : Interval c a b xs := by
  induction tiles with
  | nil => exact .done
  | cons eq _ _ ih => exact .step eq ih

theorem retile (it : Interval c a b xs) (width : ∀ z ∈ xs, c.lo z < c.hi z) :
    Tiles c a b xs := by
  induction it with
  | done => exact .nil
  | step eq _ ih =>
    exact .cons eq (eq ▸ width _ List.mem_cons_self) (ih (fun z m => width z (.tail _ m)))

theorem rebuilt (old : Tiles c l r (us ++ (xs ++ vs))) (ne : xs ≠ [])
    (removed : Interval c a b xs) (inserted : Interval k a b ys)
    (stable : Preserved c k g (us ++ vs)) :
    Interval k l r (us.map g ++ (ys ++ vs.map g)) := by
  obtain ⟨t,left,tail⟩ := split (forget old)
  obtain ⟨q,inside,right⟩ := split tail
  obtain ⟨rfl,rfl⟩ := same_end inside removed ne
  exact glue (reindex left (fun z m => stable z (List.mem_append_left _ m)))
    (glue inserted (reindex right (fun z m => stable z (List.mem_append_right _ m))))

end Sequence

end DCH.Unified.Merger.PhysMergerFinal.Border

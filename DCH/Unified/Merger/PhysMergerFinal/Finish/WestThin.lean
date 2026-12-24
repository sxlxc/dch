module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.WestLength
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
  {pre post mid raw : List Loc} {keep : Loc → Bool}

/-- In a formerly hidden run, a surviving shortcut can only start a new
visible stretch next to a changed locator. -/
theorem one_run {bad : Loc → Bool}
    (xs : List Loc)
    (quiet : ∀ l u v r, xs = l ++ u::v::r → bad u = false → bad v = false → keep v = false) :
    (xs.filter keep).length ≤ 1 + 2 * (xs.filter bad).length := by
  have estimate (v : Loc) (vs : List Loc)
      (quiet : ∀ l u w r, v::vs = l ++ u::w::r → bad u = false → bad w = false → keep w = false) :
      (vs.filter keep).length ≤ (bad v).toNat + 2 * (vs.filter bad).length := by
    induction vs generalizing v with
    | nil => simp
    | cons w rest ih =>
      specialize ih w (fun l u z r e => quiet (v::l) u z r (congrArg (v::·) e))
      specialize quiet [] v w rest rfl
      cases a : bad v <;> cases b : bad w <;> cases c : keep w <;>
        simp [a,b,c] at quiet ih ⊢ <;> omega
  cases xs with
  | nil => simp
  | cons v vs =>
    have ineq := estimate v vs quiet
    cases a : bad v <;> cases b : keep v <;> simp [a,b] at ineq ⊢ <;> omega

def Exceptions (x : Data) (d : Bool) (keep : Loc → Bool) (n : ℕ) :=
  ∀ c ∈ x.cuts d, ∃ bad : Loc → Bool, ((x.lane d).filter bad).length ≤ n ∧
    ∀ l u v r, x.lane d = l ++ u::v::r →
      u.shortcut = some c.addr → v.shortcut = some c.addr →
      bad u = false → bad v = false → keep v = false

theorem thin (changes : Exceptions x d keep n) : Thin x d keep (1+2*n) := by
  intro c mc l s r eq tags
  obtain ⟨bad,num,off⟩ := changes c mc
  have sub : (s.filter bad).length ≤ n := by
    rw [eq,List.filter_append,List.filter_append,List.length_append,List.length_append] at num
    omega
  refine (one_run (bad:=bad) s ?_).trans (by omega)
  intro before u v after_ split
  apply off (l++before) u v (after_++r)
  · simp [eq,split]
  · exact tags _ (by simp [split])
  exact tags _ (by simp [split])

end Excursion

end DCH.Unified.Merger.PhysMergerFinal.Finish

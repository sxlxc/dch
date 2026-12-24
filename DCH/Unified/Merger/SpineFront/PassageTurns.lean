module
public import DCH.Unified.Merger.SpineFront.PassageBounds
public import DCH.Unified.Merger.SpineCore.CutTags
import Mathlib.Tactic

/-! Entry and exit of the surviving marked run are the selected guards. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open DisjointCoreCreate.Bridge Extract CutList

namespace Passage

variable {τ : Params} {p lo hi l r v w : Loc} {vs pre tail lane old : List Loc}
  {c : Cut} {x : Data} {d : Bool} {J : Inputs}

open SpineCore.Init.Ends

theorem both (past : x.lane d = pre ++ lo :: p :: hi :: tail)
    (now : lane = (pre ++ [lo]) ++ vs ++ hi :: tail)
    (dir : Direction τ J x d) (ok : J.Legal)
    (br : Bracket (x.lane d) c l r) (hit : p.shortcut = some c.addr)
    (mc : c ∈ x.cuts d) (found : ∃ z ∈ lane, z.shortcut = some c.addr) :
    On p false lane ((picked lo p hi vs false).getD l) ∧
    On p true lane ((picked lo p hi vs true).getD r) := by
  have run := owner_iff dir.bare ok mc br
  obtain ⟨west,east⟩ := exposed past now br hit found
  rw [now] at west east ⊢
  constructor
  · refine found_on ?_ west
    rw [←past]
    rintro _ ⟨u,v,pair,turn,rfl⟩
    have yes : u.shortcut ≠ p.shortcut ∧ v.shortcut = p.shortcut := turn
    exact enter_guard dir ok pair ⟨fun e => yes.1 (e.trans yes.2),yes.2.trans hit⟩ br.left run
  refine found_on ?_ east
  rw [←past]
  rintro _ ⟨u,v,pair,turn,rfl⟩
  have yes : u.shortcut = p.shortcut ∧ v.shortcut ≠ p.shortcut := turn
  exact leave_guard dir ok pair ⟨fun e => yes.2 (e.symm.trans yes.1),yes.1.trans hit⟩ br.right run

theorem towards (span : lane = (pre ++ [lo]) ++ vs ++ hi :: tail)
    (inc : ordered τ lane) (left : l ∈ pre ++ [lo]) (right : r ∈ hi :: tail) :
    abscissa τ l ≤ abscissa τ ((picked lo p hi vs false).getD l) ∧
    abscissa τ ((picked lo p hi vs true).getD r) ≤ abscissa τ r := by
  rw [span] at inc
  obtain ⟨lefts,rights,cross⟩ := List.pairwise_append.mp inc
  obtain ⟨first,middle,across⟩ := List.pairwise_append.mp lefts
  constructor
  · cases eq : picked lo p hi vs false with
    | none => exact le_rfl
    | some z =>
      obtain ⟨u,v,pair,_,rfl⟩ := picked_hit eq
      change abscissa τ l ≤ abscissa τ u
      have m := pair.mem.1
      rw [List.mem_append,List.mem_cons] at m
      rcases m with (rfl|m)|m
      · rcases List.mem_append.mp left with n|n
        · exact le_of_lt ((List.pairwise_append.mp first).2.2 _ n _ List.mem_cons_self)
        rw [List.mem_singleton.mp n]
      · exact le_of_lt (across _ left _ m)
      · rw [List.mem_singleton.mp m]
        exact le_of_lt (cross _ (List.mem_append_left _ left) _ List.mem_cons_self)
  cases eq : picked lo p hi vs true with
  | none => exact le_rfl
  | some z =>
    obtain ⟨u,v,pair,_,rfl⟩ := picked_hit eq
    change abscissa τ v ≤ abscissa τ r
    have m := pair.mem.2
    rcases List.mem_append.mp m with n|n
    · exact le_of_lt (cross _ (by simp at n ⊢;tauto) _ right)
    rw [List.mem_singleton.mp n]
    rcases List.mem_cons.mp right with e|e
    · rw [e]
    exact le_of_lt ((List.pairwise_cons.mp rights).1 _ e)


end Passage
end DCH.Unified.Merger.SpineFront

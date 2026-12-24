module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseAdvance
import Mathlib.Tactic

/-! Count one iteration per clear locator or retired cut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


theorem traverse (fr : Frame x h root d past gone cs g)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail)) (east : r.shortcut = none)
    (edge : Boundary l ((vs++[r]).headD r)) (inc : past ⊆ pre++[l])
    (bound : vs.length ≤ n) :
    ∃ f del keep,
      Path root d r g l f ((visibleInside vs).length + del.length + 1) ∧
      Frame x h root d (past++vs) (gone++del) keep f := by
  induction n generalizing g l vs pre past gone cs with
  | zero =>
    have nil : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst vs
    obtain ⟨⟨_,rd,word⟩,_⟩ := entry fr lane (v:=r) (tail:=tail) edge inc
    refine ⟨g,[],cs,.pass (ends_ne fr.state lane) (.edge r (fr.next (v:=l) (a:=r) lane)
      ⟨_,rd,by rw [word,east];rfl⟩) ?_,by simpa using fr⟩
    rw [tint,ite_eq_left rfl]
    exact .done _
  | succ n ih =>
    cases vs with
    | nil => exact ih fr lane edge inc (by simp)
    | cons v vs =>
      obtain ⟨z,init,moved,suffix,f,keep,del,span,ne,next,positions,clear,count,step,later⟩ :=
        advance_mark fr lane east edge inc
      have small : suffix.length ≤ n := by
        have same := congrArg List.length span
        rw [List.length_append] at same
        have pos := List.length_pos_of_ne_nil ne
        omega
      obtain ⟨end_,rest,left,path,done⟩ := ih later next clear positions small
      have price : (visibleInside (v::vs)).length + (del++rest).length + 1 =
          (visibleInside suffix).length + rest.length + 1 + 1 := by
        have parts : visibleInside (v::vs) = visibleInside moved ++ visibleInside suffix := by
          rw [span,visibleInside,List.filter_append]
          rfl
        rw [parts,List.length_append,List.length_append]
        omega
      refine ⟨end_,del++rest,left,?_,?_⟩
      · rw [price]
        exact .pass (ends_ne fr.state lane) step path
      rw [span,←List.append_assoc,←List.append_assoc]
      exact done

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun

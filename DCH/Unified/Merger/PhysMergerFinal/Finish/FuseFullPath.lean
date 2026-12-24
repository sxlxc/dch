module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseFullAdvance
import Mathlib.Tactic

/-! The last visited vertex is the final marked or clear point of the run. -/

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


private theorem cursor_before (a : State x root h)
    (lane : x.lane d = pre ++ l::(vs ++ tail)) (stop : vs.getLast? = some r) :
    l.addr ≠ r.addr := by
  obtain ⟨init,eq⟩ := List.getLast?_eq_some_iff.mp stop
  exact ends_ne a (d:=d) (pre:=pre) (vs:=init) (tail:=tail) (by simp [lane,eq])

private theorem price (moved suffix : List Loc) (del rest : List Cut)
    (count : (visibleInside moved).length + del.length = 1) :
    (visibleInside (moved++suffix)).length + (del++rest).length =
      (visibleInside suffix).length + rest.length + 1 := by
  unfold visibleInside at *
  rw [List.filter_append,List.length_append,List.length_append]
  omega

theorem full_path (fr : Frame x h root d past gone cs g)
    (lane : x.lane d = pre ++ l::((v::vs) ++ tail))
    (stop : (v::vs).getLast? = some r) (off : Apart (v::vs) tail)
    (edge : Boundary l v) (inc : past ⊆ pre++[l])
    (bound : (v::vs).length ≤ n) :
    ∃ f del keep, Path root d r g l f ((visibleInside (v::vs)).length + del.length) ∧
      Frame x h root d (past++v::vs) (gone++del) keep (deep f r) := by
  induction n generalizing g l v vs pre past gone cs with
  | zero => simp at bound
  | succ n ih =>
    have more := cursor_before fr.state lane stop
    obtain ⟨z,init,moved,suffix,f,keep,del,span,ne,last,next,positions,clear,count,step,later⟩ :=
      advance_full (r:=r) fr lane off edge inc
    cases suffix with
    | nil =>
      rw [List.append_nil] at span
      rw [span,last] at stop
      have end_ := Option.some.inj stop
      subst z
      rw [EndPoint,ite_eq_left rfl] at later
      rw [span]
      refine ⟨f,del,keep,?_,later⟩
      rw [count]
      exact .pass more step (.done _)
    | cons w ws =>
      have small : (w::ws).length ≤ n := by
        have same := congrArg List.length span
        rw [List.length_append] at same
        have pos := List.length_pos_of_ne_nil ne
        omega
      have cut : (w::ws).getLast? = some r := by
        rw [span,List.getLast?_append] at stop
        simpa using stop
      have nextOff : Apart (w::ws) tail := by
        intro a ma
        exact off a (by rw [span];exact List.mem_append_right _ ma)
      have nz := cursor_before later.state next cut
      rw [EndPoint,ite_eq_right nz] at later
      obtain ⟨end_,rest,left,path,done⟩ :=
        ih later next cut nextOff (clear _ _ rfl) positions small
      refine ⟨end_,del++rest,left,?_,?_⟩
      · rw [span,price _ _ _ _ count]
        exact .pass more step path
      rw [span,←List.append_assoc,←List.append_assoc]
      exact done

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun

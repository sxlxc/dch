module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseBracket
import Mathlib.Tactic

/-! Recover every logical state field following a replacement. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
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

theorem cut_order (b : Bool) :
    ((result x d cs c vs).cuts b).map Cut.addr =
      (if d = b then [c.addr] else []) ++ ((discard x d cs).cuts b).map Cut.addr := by
  simp only [result,augment,List.map_append,List.map_map]
  split <;> rfl

theorem Model.updated_heads (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (inc : vs ⊆ x.lane d) (b) :
    ∃ row, g.lookup root = some row ∧
      row (cutHeadField b) = optPtr (Chord.first (result x d cs c vs) b) := by
  obtain ⟨_,lk,p⟩ := m.heads a b
  obtain ⟨_,rd,fields⟩ := m.written.old lk
  refine ⟨_,rd,?_⟩
  rw [fields,p]
  conv_rhs => rw [Chord.first,cut_order]
  by_cases e : d = b
  · subst b
    simp [optPtr]
  have off : root ∉ vs.map Loc.addr := by
    intro n
    obtain ⟨_,mv,eq⟩ := List.mem_map.mp n
    exact (first_clear a.unique d d _ (inc mv)).1 eq.symm
  have ne : cutHeadField b ≠ cutHeadField d := by
    cases b <;> cases d <;> first | contradiction | decide
  rw [ite_eq_right (by simp [first_away (m.inventory a).1 d,ne,off]),ite_eq_right e,List.nil_append]
  rfl

theorem Model.state (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (lane : x.lane d = span pre l vs r tail) (nonempty : vs ≠ []) :
    State (result x d cs c vs) root g := by
  have inc : vs ⊆ x.lane d := by intro v n;simp [lane,span,n]
  obtain ⟨nd,live,_⟩ := m.inventory a
  obtain ⟨unique,keys⟩ := m.written.ids nd live
  refine ⟨unique,keys,m.updated_heads a inc,fun b => m.written.lanes (m.lanes a b)
    (first_clear nd b d),?_,m.all_guards a lane nonempty,?_⟩
  · intro b
    filter_upwards [a.order b] with τ ord
    exact List.pairwise_map.mpr ord
  intro b v mv i eq
  change v ∈ (x.lane b).map (paint c.addr vs) at mv
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mv
  change (if w.addr ∈ vs.map Loc.addr then some c.addr else w.shortcut) = some i at eq
  rw [cut_order]
  split at eq
  next yes =>
    have e := (a.mem_marked mw inc yes).2
    subst b
    cases Option.some.inj eq
    simp
  next no =>
    exact List.mem_append_right _ (m.mark a mw (fun n => no (List.mem_map_of_mem n)) eq)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse

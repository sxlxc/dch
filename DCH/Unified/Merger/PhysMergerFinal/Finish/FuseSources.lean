module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseTracking
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TagInvariant
import Mathlib.Tactic

/-! Sources of cut tips after a historical replacement. -/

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

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


theorem Model.source_tips (m : Model x h root d l r vs gone cs k c g)
    (lane : x.lane d = span pre l vs r tail)
    (mu : u ∈ (result x d cs c vs).cuts b) :
    (u.left.point ∈ (x.lane b).map Loc.point ∧ u.right.point ∈ (x.lane b).map Loc.point) ∨
      ∃ z ∈ x.cuts b, u.left.point = z.left.point ∧ u.right.point = z.right.point := by
  change u ∈ (if d = b then [c] else []) ++ ((discard x d cs).cuts b).map (paintCut c.addr vs) at mu
  rcases List.mem_append.mp mu with fresh|prev_
  · split at fresh
    next eq =>
      subst b
      have eq := List.mem_singleton.mp fresh
      subst u
      obtain ⟨_,_,blk⟩ := m.out.split
      left
      rw [lane,blk.left,blk.right]
      simp [span]
    contradiction
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp prev_
  exact .inr ⟨z,m.previous mz,rfl,rfl⟩

theorem Model.tips {J : Inputs} {G : Finset Point}
    (m : Model x h root d l r vs gone cs k c g) (lane : x.lane d = span pre l vs r tail)
    (old : ∀ b, SpineFront.HistoricalTips x J G b) :
    ∀ b, SpineFront.HistoricalTips (result x d cs c vs) J G b := by
  intro b
  have pts : ((result x d cs c vs).lane b).map Loc.point = (x.lane b).map Loc.point := by
    exact paint_points
  apply (old b).renew pts
  intro u mu q mq
  rcases m.source_tips lane mu with live | ⟨z,mz,west,east⟩
  · left
    rw [pts]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mq
    rcases mq with rfl|rfl
    · exact live.1
    exact live.2
  rw [west,east] at mq
  exact .inr ⟨_,mz,mq⟩

theorem Model.tagged (m : Model x h root d l r vs gone cs k c g)
    (lane : x.lane d = span pre l vs r tail) (old : TaggedCuts x)
    (src : ∀ b, ∀ z ∈ (x.lane b).map Loc.point, Columns.side z = b) :
    TaggedCuts (result x d cs c vs) := by
  intro b u mu
  rcases m.source_tips lane mu with live | ⟨z,mz,west,east⟩
  · exact ⟨src b _ live.1,src b _ live.2⟩
  rw [west,east]
  exact old b z mz

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse

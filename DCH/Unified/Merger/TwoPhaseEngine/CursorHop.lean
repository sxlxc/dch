module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontPatch
import Mathlib.Tactic

/-! Physical outward steps use the adjacent locator when uncovered and
the distant guard's cache backlink when the adjacent locator is covered.
They hold their position at an end of the lane. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Overlay Filter PhysMergerStep DisjointCoreTwoPhase ColumnRay Historical CutList
open scoped Classical

namespace Cursor

/-- A deep row belongs to the same shortcut as the source. Its marker
is recovered from the source when following that shortcut's far guard. -/
def Covered (row r : TieBookWrapper.Row) (i : ℕ) :=
  r 7 = .ptr i ∨ r 7 = .scalar 1 ∧ row 7 = .ptr i

def Hop (h : Heap) (east : Bool) (v w : Loc) :=
  ∃ row, h.lookup v.addr = some row ∧
    ((row (if east then 1 else 3) = .nil ∧ v = w) ∨
      ∃ j r, row (if east then 1 else 3) = .ptr j ∧ h.lookup j = some r ∧
        ((r 7 = .nil ∧ j = w.addr) ∨
          ∃ i cut k cache, Covered row r i ∧ h.lookup i = some cut ∧
            cut (if east then 9 else 8) = .ptr k ∧ h.lookup k = some cache ∧
            cache 6 = .ptr w.addr))

inductive Walk (h : Heap) (east : Bool) : ℕ → Loc → Loc → Prop
  | nil {v} : Walk h east 0 v v
  | cons {v w z n} : Hop h east v w → Walk h east n w z → Walk h east (n+1) v z

variable {h g : Heap} {east : Bool} {v w : Loc} {n : ℕ}

theorem Hop.mono (go : Hop h east v w) (inc : CertRefine.Seed.Contains h g) : Hop g east v w := by
  obtain ⟨_,rd,rest⟩ := go
  refine ⟨_,inc _ _ rd,?_⟩
  rcases rest with stop|⟨_,_,step,lk,tail⟩
  · exact .inl stop
  refine .inr ⟨_,_,step,inc _ _ lk,?_⟩
  rcases tail with plain|⟨_,_,_,_,ptr,cut,guard,cache,back⟩
  · exact .inl plain
  exact .inr ⟨_,_,_,_,ptr,inc _ _ cut,guard,inc _ _ cache,back⟩

theorem Walk.mono (go : Walk h east n v w) (inc : CertRefine.Seed.Contains h g) :
    Walk g east n v w := by
  induction go with
  | nil => exact .nil
  | cons first _ ih => exact .cons (first.mono inc) ih

end Cursor

end DCH.Unified.Merger.TwoPhaseEngine

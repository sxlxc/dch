module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenTouch
import Mathlib.Tactic

/-! A constant-cost join for two lists of site headers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open TwoPhaseEngine Fusion MergerBands
open Refine (StackRows stackHead)
open DCH.Unified.JoinDelete
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace WingChain
variable {s t : Small} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}

open CutList
variable {i j : Fin 10}

def sew (i j : Fin 10) : Step 8 10 := .seq (.write 1 j 2) (.write 2 i 1)

def knot (i j : Fin 10) : Routine 8 10 :=
  ifEq 0 4 ((Step.copy 2 0).toRoutine 7)
    (ifEq 2 4 ((Step.copy 1 3).toRoutine 7) ((sew i j).toRoutine 7))

structure Knotted (h : Heap) (t : Small) (i j : Fin 10) (zs : List SiteData) : Prop where
  touch : Touch h t.heap i j zs
  line : Chain t.heap i j zs
  head : t.reg 0 = beginAt zs
  tail : t.reg 3 = endAt zs

theorem knot_runs (left : Chain s.heap i j xs) (right : Chain s.heap i j ys)
    (one : s.reg 0 = beginAt xs) (two : s.reg 1 = endAt xs) (three : s.reg 2 = beginAt ys)
    (four : s.reg 3 = endAt ys) (zero : s.reg 4 = .nil)
    (ne : i ≠ j) (nd : ((xs ++ ys).map SiteData.addr).Nodup) :
    ∃ t, (knot i j).Runs s t 5 s.size ∧ Knotted s.heap t i j (xs ++ ys) := by
  by_cases a : xs = []
  · subst xs
    let t := s.put 0 (s.reg 2)
    have move : ((Step.copy 2 0).toRoutine 7).Runs s t 1 s.size :=
      (Step.sound _ _ (show (Step.copy 2 0).exec s = some t from rfl)).1
    refine ⟨t,(ifEq_true (one.trans zero.symm) move).mono (by decide) (max_le le_rfl le_rfl),
      Touch.idle ..,right,?_,?_⟩
    · simpa [t,Store.put] using three
    simpa [t,Store.put] using four

  have flag : s.reg 0 ≠ s.reg 4 := by
    rw [one,zero]
    cases xs <;> simp [beginAt,optPtr] at a ⊢
  cases ys with
  | nil =>
    rw [List.append_nil]
    let t := s.put 3 (s.reg 1)
    have move : ((Step.copy 1 3).toRoutine 7).Runs s t 1 s.size :=
      (Step.sound _ _ (show (Step.copy 1 3).exec s = some t from rfl)).1
    refine ⟨t,(ifEq_false flag (ifEq_true (three.trans zero.symm) move)).mono (by decide)
      (max_le le_rfl (max_le le_rfl le_rfl)),Touch.idle ..,left,?_,?_⟩
    · simpa [t,Store.put] using one
    simpa [t,Store.put] using two
  | cons y ys =>
    obtain ⟨l,x,rfl⟩ : ∃ l x, xs = l ++ [x] := by
      cases rev : xs.reverse with
      | nil => simp at rev; contradiction
      | cons x l => exact ⟨l.reverse,x,by simpa using congrArg List.reverse rev⟩
    have rightFlag : s.reg 2 ≠ s.reg 4 := by
      change s.reg 2 = .ptr y.addr at three
      rw [three,zero];simp
    obtain ⟨r,rx,_,_⟩ := left l x [] rfl
    obtain ⟨v,ry,_,_⟩ := right [] y ys rfl
    let t : Small := ⟨s.reg,setBoth s.heap i j x y r v⟩
    have away : y.addr ≠ x.addr := by
      rw [List.map_append] at nd
      have off := (List.nodup_append.mp nd).2.2
      exact (off _ (List.mem_map.mpr ⟨x,by simp,rfl⟩) _ List.mem_cons_self).symm

    have move : ((sew i j).toRoutine 7).Runs s t 3 s.size := by
      have yes : (sew i j).exec s = some t := by
        change s.reg 2 = .ptr y.addr at three
        rw [end_cons] at two
        simp [sew,Step.exec,t,setBoth,two,three,rx,ry,away]
      exact (Step.sound _ _ yes).1
    refine ⟨t,(ifEq_false flag (ifEq_false rightFlag move)).mono le_rfl
      (max_le le_rfl (max_le le_rfl le_rfl)),Touch.both rx ry,left.join right ne rx ry nd,?_,?_⟩
    · change s.reg 0 = _
      rw [one]
      cases l <;> rfl
    rw [end_more]
    exact four

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish

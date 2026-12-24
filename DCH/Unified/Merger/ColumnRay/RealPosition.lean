module
public import DCH.Unified.Merger.ColumnRay.RealSeek
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

variable {s : StoreCol} {o f : Rows} {phi : ℕ} {l r : List Loc} {wall : Bool}
  {q : Query} {xs ys : List Item}

def stage : Step R_tp 10 := .seqList [
  .copy (high 0) (port 0),.copy (cell rItem) (port 31),
  .ifEq (port 31) (high 26)
    (.seq (.clear (port 29)) (.copy (high 24) (port 28)))
    (.seq (.copy (high 24) (port 29)) (.read (port 31) nextField (port 28))),
  .ifEq (port 28) (high 26) (.clear (port 30)) (.copy (high 25) (port 30)),
  .copy (port 28) (port 1),.clear (port 2),.clear (port 27)]

structure Ends (g : Fin 32 → Word) (xs ys : List Item) : Prop where
  first : g 29 = endWord false xs
  pred : g 31 = endWord true xs
  succ : g 28 = endWord false ys
  last : g 30 = endWord true ys

theorem stage_runs {t} (c : Core s xs ys phi o f) (k : Fixed s t)
    (ptr : t.reg (cell rItem) = endWord true xs) :
    ∃ u, (stage.toRoutine (port 27)).Runs t u 17 t.size ∧ Same t u ∧
      Ends (low u).reg xs ys ∧ (low u).reg 0 = bankRegs s 0 ∧ (low u).reg 2 = .nil ∧
      (low u).reg 1 = endWord false ys ∧ (low u).reg 27 = .nil := by
  have zero : t.reg (high 26) = .nil := (k.bank 26 (by decide)).trans c.nil
  have root : t.reg (high 0) = bankRegs s 0 := k.bank 0 (by decide)
  have first : t.reg (high 24) = endWord false (xs++ys) := (k.bank 24 (by decide)).trans c.first
  have last : t.reg (high 25) = endWord true (xs++ys) := (k.bank 25 (by decide)).trans c.last
  let a := ((t.put (port 0) (bankRegs s 0)).put (port 31) (endWord true xs)).put
    (port 29) (endWord false xs)
  let b := ((a.put (port 28) (endWord false ys)).put (port 30) (endWord true ys)).put
    (port 1) (endWord false ys)
  let u := (b.put (port 2) .nil).put (port 27) .nil
  have ex : stage.exec t = some u := by
    have succ : ∀ i, endWord true xs = .ptr i →
        ∃ row, t.heap.lookup i = some row ∧ row nextField = endWord false ys := by
      intro i e
      rcases c.model with ⟨_,z,_⟩|⟨_,_,_,_,_,ord,_,_,_,_,dll,_⟩
      · simp [(List.append_eq_nil_iff.mp z).1,endWord,optPtr] at e
      rw [ord,List.map_append] at dll
      have m : (xs.map Item.addr).getLast? = some i := by
        cases h : (xs.map Item.addr).getLast? <;> simp [endWord,h,optPtr] at e ⊢;exact e
      obtain ⟨row,lk,n⟩ := nextOfLast dll m
      exact ⟨_,by rw [k.heap,c.heap];exact lookup_union_owned lk,n⟩
    unfold high at first last zero root
    unfold cell at ptr
    have right : ys = [] ∨ (endWord false ys ≠ .nil ∧
        t.reg (slot (laneReg 25)) = endWord true ys) := by
      by_cases e : ys = []
      · exact .inl e
      refine .inr ⟨by cases ys <;> simp [endWord,optPtr] at *,?_⟩
      rw [last,endWord,List.map_append,List.getLast?_append_of_ne_nil _ (by simpa)]
      rfl
    clear last
    cases h : (xs.map Item.addr).getLast? with
    | none =>
      have emp : xs = [] := by simpa using h
      subst xs
      simp only [List.nil_append] at first
      rcases right with rfl|⟨ne,rl⟩ <;>
        simp (disch := first | apply Fusion.slots_ne;decide | apply Fusion.ports;decide | exact apart _ _ | exact Fusion.separate _ _) [stage,Step.exec,Step.seqList,Store.put,u,b,a,
          show endWord false [] = .nil from rfl,show endWord true [] = .nil from rfl,
          high,cell, *]
    | some i =>
      have e : endWord true xs = .ptr i := by simp [endWord,h,optPtr]
      obtain ⟨row,lk,n⟩ := succ i e
      have fst : endWord false (xs++ys) = endWord false xs := by
        cases xs
        · contradiction
        rfl
      rw [fst] at first
      rw [e] at ptr
      rcases right with rfl|⟨ne,rl⟩ <;>
        simp (disch := first | apply Fusion.slots_ne;decide | apply Fusion.ports;decide | exact apart _ _ | exact Fusion.separate _ _) [stage,Step.exec,Step.seqList,Store.put,u,b,a,
          high,cell,show endWord false [] = .nil from rfl,
          show endWord true [] = .nil from rfl, *]
  refine ⟨u,(Step.sound _ _ ex).1.mono (by decide) le_rfl,⟨rfl,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · funext j;simp [bankRegs,Fusion.reg_saved,u,b,a,Store.put,apart]
  all_goals simp (disch := first | apply Fusion.slots_ne;decide | apply Fusion.ports;decide | exact apart _ _ | exact Fusion.separate _ _) [Fusion.reg_low,u,b,a,Store.put]

end DCH.Unified.Merger.ColumnRay.Exact

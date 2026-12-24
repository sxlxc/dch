module
public import DCH.Unified.Merger.SplitterFast.Pop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

variable {s : Mem} {xs : List Item} {p : ℕ} {h f : Rows}

theorem popMin_runs (a : Ready s xs p h f) :
    ∃ t q g w, popMin.Runs s t w s.size ∧ Ready t xs.tail q g f ∧
      t.reg 29 = keyWord xs.head? ∧ t.reg 30 = payWord xs.head? ∧
      w + C_pot_del*q ≤ C_pot_del*p+C_del+16 := by
  by_cases e : xs = []
  · subst xs
    exact popEmpty (d:=24) (l:=nextField) a a.left
  obtain ⟨i,ys,rfl⟩ : ∃ i ys, xs = i :: ys := by
    cases xs with | nil => contradiction | cons i ys => exact ⟨i,ys,rfl⟩
  have finger : s.reg 24 = .ptr i.addr := by
    rw [a.left,firstPtr];rfl
  obtain ⟨row,lk,k,v⟩ := a.lookup (show i ∈ i :: ys by simp)
  let z := ((s.put 1 (.ptr i.addr)).put 29 (.scalar i.key)).put 30 i.payload
  have pre : ∃ u, (popPrep 24 nextField).exec s = some u ∧ Prepared s u i ys := by
    by_cases one : ys = []
    · subst ys
      refine ⟨(z.put 24 .nil).put 25 .nil,?_,?_⟩
      · simp +decide [popPrep,Step.seqList,Step.exec,Store.put,finger,lk,k,v,a.right,lastPtr,optPtr,z]
      · constructor <;> simp +decide [z,Store.put,firstPtr,lastPtr,optPtr,a.null,a.unit]
    have two : s.reg 24 ≠ s.reg 25 := a.distinct (by simp;have := List.length_pos_of_ne_nil one;omega)
    rw [finger] at two
    have move := nextLink a lk
    refine ⟨z.put 24 (row nextField),?_,?_⟩
    · simp +decide [popPrep,Step.seqList,Step.exec,Store.put,finger,lk,k,v,two,z]
    · constructor <;> simp +decide [z,Store.put,move,a.null,a.unit,a.right]
      cases ys with | nil => contradiction | cons j js => rfl
  obtain ⟨u,ex,ok⟩ := pre
  exact popLive (pre:=[]) (suf:=ys) a ex ok

theorem popMax_runs (a : Ready s xs p h f) :
    ∃ t q g w, popMax.Runs s t w s.size ∧ Ready t xs.dropLast q g f ∧
      t.reg 29 = keyWord xs.getLast? ∧ t.reg 30 = payWord xs.getLast? ∧
      w + C_pot_del*q ≤ C_pot_del*p+C_del+16 := by
  by_cases e : xs = []
  · subst xs
    exact popEmpty (d:=25) (l:=prevField) a a.right
  obtain ⟨ys,i,rfl⟩ : ∃ ys i, xs = ys ++ [i] := by
    exact ⟨xs.dropLast,xs.getLast e,(List.dropLast_append_getLast e).symm⟩
  have finger : s.reg 25 = .ptr i.addr := by
    rw [a.right,lastPtr,List.getLast?_append];simp [optPtr]
  obtain ⟨row,lk,k,v⟩ := a.lookup (show i ∈ ys ++ [i] by simp)
  let z := ((s.put 1 (.ptr i.addr)).put 29 (.scalar i.key)).put 30 i.payload
  have pre : ∃ u, (popPrep 25 prevField).exec s = some u ∧ Prepared s u i ys := by
    by_cases one : ys = []
    · subst ys
      refine ⟨(z.put 24 .nil).put 25 .nil,?_,?_⟩
      · simp +decide [popPrep,Step.seqList,Step.exec,Store.put,finger,lk,k,v,a.left,firstPtr,optPtr,z]
      · constructor <;> simp +decide [z,Store.put,firstPtr,lastPtr,optPtr,a.null,a.unit]
    have two : s.reg 24 ≠ s.reg 25 := a.distinct (by simp;have := List.length_pos_of_ne_nil one;omega)
    rw [finger] at two
    have move := prevLink a one lk
    refine ⟨z.put 25 (row prevField),?_,?_⟩
    · simp +decide [popPrep,Step.seqList,Step.exec,Store.put,finger,lk,k,v,two,z]
    · constructor <;> simp +decide [z,Store.put,move,a.null,a.unit,a.left]
      cases ys with | nil => contradiction | cons j js => rfl
  obtain ⟨u,ex,ok⟩ := pre
  simpa [popMax,keyWord,payWord] using
    popLive (pre:=ys) (suf:=[]) (by simpa using a) ex
      (show Prepared s u i (ys ++ []) from by simpa using ok)

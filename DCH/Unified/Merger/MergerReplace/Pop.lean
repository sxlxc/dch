module

public import DCH.Unified.Merger.MergerReplace.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

abbrev regs := 80
abbrev State := Store regs 10
abbrev Code := Routine regs 10

namespace Dispose
open Seed (bank)

def pop : Step regs 10 := .seqList [
  .read 10 1 13, .read 10 2 12, .read 10 3 (bank false 0),
  .read 10 4 (bank false 24), .free 10, .copy 13 10]

def free : Code := ifEq 12 11 (Seed.dropTree false)
  (RegisterMap.program physSplitter.reclaim (bank false))

def step : Code := .seq 8 (pop.toRoutine 8) free

variable {base h frame : Rows 10} {band i p : ℕ} {next : Word} {row : Row}
    {z : Segment} {s : State}

theorem free_runs (a : Handle base band next z row p h)
    (heap : s.heap = h ∪ frame) (sep : h.Disjoint frame)
    (mode : s.reg 12 = row 2) (root : s.reg (bank false 0) = row 3)
    (head : s.reg (bank false 24) = row 4) (nil : s.reg 11 = .nil) :
    ∃ t, free.Runs s t (physSplitter.C*(1+h.keys.card)+1) s.size ∧
      t.heap = frame ∧ ∀ j : Fin regs, j.val < 16 → t.reg j = s.reg j := by
  cases a with
  | @opened w xs p h shape _ =>
    simp +decide [descriptor] at mode root head
    let emb := Seed.disposeBank.trans (bank false)
    let u := RegisterMap.gather emb s
    have tree : OpenShape (u.reg FingerTree24.reclaimRoot) xs p h := by
      change OpenShape (s.reg (bank false 0)) xs p h
      rw [root]; exact shape
    have first : u.reg FingerTree24.reclaimHead = firstPtr xs := head
    obtain ⟨v,run,out⟩ := Splitter.reclaimTreeRoutine_runs tree first heap sep
    have go := RegisterMap.runs _ emb s.reg run
    unfold u at go
    rw [RegisterMap.store_gather] at go
    have le := Nat.mul_le_mul_right (1+h.keys.card)
      (show 1000 ≤ physSplitter.C from Splitter.Full.cap_min)
    refine ⟨_,(ifEq_true (mode.trans nil.symm) go).mono (by omega)
      (max_le le_rfl le_rfl),out,?_⟩
    exact fun _ hj => RegisterMap.outside emb s.reg v.reg
      (fun j => Seed.outside hj false (Seed.disposeBank j))
  | @closed w xs c p h tree _ _ =>
    simp +decide [descriptor] at mode root
    let u := RegisterMap.gather (bank false) s
    have closed : physSplitter.closed (u.reg 0) (Splitter.values xs) c p h := by
      change physSplitter.closed (s.reg (bank false 0)) _ _ _ _
      rw [root];exact tree
    obtain ⟨v,run,out⟩ := physSplitter.reclaim_runs u closed heap sep
    have go := RegisterMap.runs _ (bank false) s.reg run
    unfold u at go
    rw [RegisterMap.store_gather] at go
    have ne : s.reg 12 ≠ s.reg 11 := by simp [mode,nil]
    exact ⟨_,(ifEq_false ne go).mono le_rfl (max_le le_rfl le_rfl),out,
      fun _ hj => RegisterMap.outside _ _ _ (Seed.outside hj false)⟩

theorem Handle.next_eq (a : Handle base band next z row p h) :
    row 1 = next ∧ row 0 = .ptr band := by
  cases a <;> simp +decide [descriptor]

theorem step_runs (a : Handle base band next z row p h)
    (heap : s.heap = (h ∪ frame).insert i row) (sep : h.Disjoint frame)
    (fresh : i ∉ h ∪ frame) (ptr : s.reg 10 = .ptr i) (nil : s.reg 11 = .nil) :
    ∃ t, step.Runs s t (physSplitter.C*(1+h.keys.card)+13) s.size ∧
      t.heap = frame ∧ t.reg 10 = next ∧ t.reg 11 = .nil ∧ t.reg 9 = s.reg 9 := by
  have lk : s.heap.lookup i = some row := by rw [heap,Finmap.lookup_insert]
  have del : s.heap.erase i = h ∪ frame := by
    rw [heap]
    apply Finmap.ext_lookup
    intro j
    by_cases e : j = i
    · subst j;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr fresh]
    rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]
  let u : State := ⟨(((((s.put 13 (row 1)).put 12 (row 2)).put (bank false 0) (row 3)).put
    (bank false 24) (row 4)).put 10 (row 1)).reg,h ∪ frame⟩
  have ev : pop.exec s = some u := by
    simp +decide [pop,Step.seqList,Step.exec,Store.put,u,ptr,lk,Finmap.mem_of_lookup_eq_some lk,del]
  have go : (pop.toRoutine 8).Runs s u 11 s.size := (Step.sound _ _ ev).1
  obtain ⟨t,run,out,save⟩ := free_runs (s:=u) a rfl sep
    (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
    (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put,nil])
  refine ⟨t,(Routine.seq_runs 8 go run).mono (by omega) (max_le le_rfl go.output_size),out,?_⟩
  rw [save 10 (by decide),save 11 (by decide),save 9 (by decide)]
  simp +decide [u,Store.put,nil,(Handle.next_eq a).1]

end Dispose

end DCH.Unified.Merger.MergerReplace

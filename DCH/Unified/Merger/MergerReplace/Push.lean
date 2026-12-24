module

public import DCH.Unified.Merger.MergerReplace.Pop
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

namespace Build
open Seed (bank)
open FingerTree24Mut (C_pot_ins)

def push (side : Bool) : Step regs 10 := .seqList [
  .alloc 11,.write 11 0 14,.write 11 1 10,.write 11 3 (bank side 0),
  .write 11 4 (bank side 24),.write 11 5 (bank side 25),
  .write 11 6 (bank side 26),.copy 11 10]

def add (side : Bool) : Code := .seq 8 (Seed.call side) ((push side).toRoutine 8)

variable {base core h g frame : Rows 10} {root band p q : ℕ}
    {I : Inputs} {loc : LocatorTable} {d : Directory} {zs : List Segment}
    {s : State} {side : Bool}

theorem promote {ps : List Point} {xs : List Item}
    (a : Seed.Payloads core side ps xs) (inc : Seed.Contains core base) :
    Seed.Payloads base side ps xs := by
  unfold Seed.Payloads at *
  induction a with
  | nil => exact .nil
  | cons one _ ih =>
    obtain ⟨k,j,p,r,lk,rest⟩ := one
    exact .cons ⟨k,j,p,r,inc _ _ lk,rest⟩ ih

structure Ready (s : State) (band root : ℕ) (base frame : Rows 10)
    (zs : List Segment) (p : ℕ) (h : Rows 10) : Prop where
  heap : s.heap = h ∪ frame
  sep : h.Disjoint frame
  trees : Forest base band (s.reg 10) zs p h
  dir : s.reg 9 = .ptr root
  saved : s.reg 14 = .ptr band

theorem push_runs (side : Bool) {ps : List Point}
    (heap : s.heap = g ∪ (h ∪ frame)) (sep : h.Disjoint frame)
    (tail : Forest base band (s.reg 10) zs q h)
    (block : Seed.Block s side core ps p g (h ∪ frame))
    (inc : Seed.Contains core base) (dir : s.reg 9 = .ptr root) (saved : s.reg 14 = .ptr band) :
    ∃ t owned, ((push side).toRoutine 8).Runs s t 15 (s.size+1) ∧
      Ready t band root base frame (⟨side,ps⟩::zs) (physSplitter.scale*p+q) owned ∧
      t.reg 0 = s.reg 0 := by
  obtain ⟨xs,a,data⟩ := block
  let i := s.heap.keys.sup Nat.succ
  let row := descriptor band (s.reg 10) .nil (s.reg (bank side 0))
    (s.reg (bank side 24)) (s.reg (bank side 25)) (s.reg (bank side 26))
  let t : State := ⟨((s.put 11 (.ptr i)).put 10 (.ptr i)).reg,s.heap.insert i row⟩
  have ev : (push side).exec s = some t := by
    cases side <;> simp +decide [push,Step.seqList,Step.exec,Store.put,t,i,row,descriptor,saved]
    all_goals congr 1; funext f; fin_cases f <;> simp
  have ng : i ∉ (g ∪ h) ∪ frame := by rw [rows_union_assoc,←heap];exact fresh_notMem_heap _
  rw [Finmap.mem_union,not_or] at ng
  obtain ⟨gh,gf⟩ := rows_disjoint_union_right.mp a.disj
  have handle : Handle base band (s.reg 10) ⟨side,ps⟩ row (physSplitter.scale*p) g := by
    have l : s.reg (bank side 24) = firstPtr xs := a.left
    have r : s.reg (bank side 25) = lastPtr xs := a.right
    have n : s.reg (bank side 26) = .scalar xs.length := a.count
    unfold row
    rw [l,r,n]
    exact .opened a.shape (promote data inc)
  refine ⟨t,(g ∪ h).insert i row,(Step.sound _ _ ev).1,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · change s.heap.insert i row = _
    rw [heap,← rows_union_assoc,rows_insert_union ng.2]
  · exact rows_disjoint_insert_left (rows_disjoint_union_left.mpr ⟨gf,sep⟩) ng.2
  · rw [show t.reg 10 = .ptr i by simp [t,Store.put]]
    exact .cons handle tail gh ng.1
  all_goals simp +decide [t,Store.put,dir,saved]

theorem add_runs (side : Bool) (legal : I.Legal)
    (rep : CoreRep d root I loc core) (inc : Seed.Contains core base)
    (a : Ready s band root base frame zs q h) :
    ∃ t owned p k, (add side).Runs s t k (s.size + 2*(I.side side).length + 2) ∧
      Ready t band root base frame (⟨side,I.side side⟩::zs) (physSplitter.scale*p+q) owned ∧
      t.reg 0 = s.reg 0 ∧ k + C_pot_ins*p ≤ (Splitter.extendCost+8)*(I.side side).length + 33 := by
  have more : Seed.Contains core s.heap := by
    intro i r lk
    have rd := a.trees.contains _ _ (inc _ _ lk)
    rw [a.heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  obtain ⟨u,p,g,w,go,eq,block,cost,save⟩ := Seed.call_runs rep legal s side more a.dir
  have keep (i : Fin regs) (m : i.val < 16) := save i (Seed.outside m side)
  have tail : Forest base band (u.reg 10) zs q h := by
    rw [keep 10 (by decide)];exact a.trees
  rw [a.heap] at eq block
  obtain ⟨t,owned,run,b,first⟩ := push_runs side eq a.sep tail block inc
    ((keep 9 (by decide)).trans a.dir) ((keep 14 (by decide)).trans a.saved)
  have sz := go.output_size
  exact ⟨t,owned,p,_,(Routine.seq_runs 8 go run).mono le_rfl (by omega),b,
    first.trans (keep 0 (by decide)),by omega⟩

end Build

end DCH.Unified.Merger.MergerReplace

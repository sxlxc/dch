module

public import DCH.Unified.Merger.PhysMergerImpl.Focus
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)


open Search (atAddr model node)

def edge (side : Bool) : Fin 10 := if side then 2 else 1
def startSeek (side : Bool) : Step 16 10 :=
  .seqList [.read 0 0 2,.read 2 0 2,.read 9 (edge side) 0,.read 0 4 0,.read 0 4 0,.read 0 0 3]
def advance : Step 16 10 := .seq (.read 0 4 0) (.read 0 0 3)
def walk : CertRefine.Program := repeatWhileNeq 3 2 8 (advance.toRoutine 8)
def seek (side : Bool) : CertRefine.Program := .seq 8 ((startSeek side).toRoutine 8) walk

variable {A : SymSearchChain} {a : ℕ → ℕ} {j : Links} {s : Mem} {i n : ℕ}

theorem walk_runs (stored : PtrChainStored s.heap a A j)
    (bound : n < A.length) (beginAt : 2 ≤ i) (le : i ≤ n)
    (ordered : ∀ t, 2 ≤ t → t < n → (A.node t).point.pt.1 ≠ (A.node n).point.pt.1)
    (ptr : s.reg 0 = .ptr (a i)) (key : s.reg 2 = .scalar (A.node n).point.pt.1)
    (current : s.reg 3 = .scalar (A.node i).point.pt.1) :
    ∃ t, walk.Runs s t (5*(n-i)+1) s.size ∧ t.heap = s.heap ∧
      t.reg 0 = .ptr (a n) ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 := by
  induction le using Nat.decreasingInduction generalizing s with
  | self =>
    exact ⟨s,(whileNeq_done (body:=advance.toRoutine 8) (g:=8)
      (current.trans key.symm)).mono (by omega) le_rfl,rfl,ptr,rfl,rfl⟩
  | of_succ i lt ih =>
    have diff : s.reg 3 ≠ s.reg 2 := by rw [key,current];exact fun e => ordered i beginAt lt (Word.scalar.inj e)
    let u := (s.put 0 (.ptr (a (i+1)))).put 3 (.scalar (A.node (i+1)).point.pt.1)
    have next : i+1 < A.length := by omega
    have ev : advance.exec s = some u := by
      simp +decide [advance,Step.exec,u,ptr,stored.nodeRow i (by omega),ptrRow,next.ne,
        Store.put,stored.nodeRow _ next]
    have go : (advance.toRoutine 8).Runs s u 3 s.size := (Step.sound _ _ ev).1
    obtain ⟨t,run,heap,hit,pkt,root⟩ := ih (s:=u) stored (by omega)
      (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put,key]) (by simp [u,Store.put])
    have sz := go.output_size
    exact ⟨t,(whileNeq_step diff go run).mono (by omega) (by omega),heap,hit,
      pkt.trans (by simp +decide [u,Store.put]),root.trans (by simp +decide [u,Store.put])⟩

theorem seek_runs {side : Bool} {dir loc base : ℕ} {r b l : Row}
    (stored : PtrChainStored s.heap a A j) (bound : n < A.length) (start : 2 ≤ n)
    (ordered : ∀ t, 2 ≤ t → t < n → (A.node t).point.pt.1 ≠ (A.node n).point.pt.1)
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr loc)
    (header : s.heap.lookup dir = some r) (front : r (edge side) = .ptr (a 0))
    (shell : s.heap.lookup loc = some l) (field : l 0 = .ptr base)
    (data : s.heap.lookup base = some b) (x : b 0 = .scalar (A.node n).point.pt.1) :
    ∃ t, (seek side).Runs s t (5*n+3) s.size ∧ t.heap = s.heap ∧
      t.reg 0 = .ptr (a n) ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 := by
  let u := (((s.put 2 (.scalar (A.node n).point.pt.1)).put 0 (.ptr (a 0))).put 0
    (.ptr (a 1))).put 0 (.ptr (a 2))
  let v := u.put 3 (.scalar (A.node 2).point.pt.1)
  have ev : (startSeek side).exec s = some v := by
    simp +decide [startSeek,Step.seqList,Step.exec,top,cur,header,front,shell,field,data,x,
      stored.nodeRow 0 (by omega),stored.nodeRow 1 (by omega),stored.nodeRow 2 (by omega),
      ptrRow,show 1 ≠ A.length by omega,show 2 ≠ A.length by omega,Store.put,u,v]
  have go : ((startSeek side).toRoutine 8).Runs s v 11 s.size := (Step.sound _ _ ev).1
  obtain ⟨t,run,heap,hit,pkt,root⟩ := walk_runs (s:=v) stored bound le_rfl start ordered
    (by simp +decide [u,v,Store.put]) (by simp +decide [u,v,Store.put]) (by simp [v,Store.put])
  have sz := go.output_size
  exact ⟨t,(Routine.seq_runs 8 go run).mono (by omega) (by omega),heap,hit,
    pkt.trans (by simp +decide [u,v,Store.put]), root.trans (by simp +decide [u,v,Store.put])⟩

end Link

end DCH.Unified.Merger.PhysMergerImpl

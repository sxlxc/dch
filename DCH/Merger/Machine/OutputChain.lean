module

public import DCH.Merger.Machine.PhysicalChain
public import DCH.Merger.Machine.Publish
import Mathlib.Tactic

/-! Append no permanent records during output transfer. Walking a
reverse thread and prepending each locator allocates one output-list
cell per reported point. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.OutputMachine
open PointerMachine FingerTree.Code FingerTree.Code.Flow Publish

def blocks (b : Fin 3) : Block (Fin 3) :=
  match b.val with
  | 0 => ⟨[],.equal 0 3 2 1⟩
  | 1 => ⟨[.allocate 6,.put ⟨6,0,0⟩,.put ⟨6,1,2⟩,.copy 6 2,.read 0 7 0],.go 0⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 3) (m : Memory) := state blocks (entry blocks b) m

private theorem extend_nodes {h : Storage} {i : ℕ} (fresh : i ∉ h.keys) (r : Fin 9 → Word)
    {p ns xs} (w : Nodes Publish.program h p ns xs) : Nodes Publish.program (h.insert i r) p ns xs := by
  induction w with
  | nil => exact .nil
  | @cons n a row ns xs lk point tail ih =>
    have ne : n≠i := fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some lk)
    exact .cons (by simpa [Finmap.lookup_insert_of_ne,ne] using lk) point ih

theorem loop (xs : List Cell) (base : Storage) (s : Chain base 7 xs)
    (m : Memory) (ns acc : List ℕ) (built : Allocated base m.heap ns)
    (nodes : Nodes Publish.program m.heap (m.regs 2) ns acc)
    (cur : m.regs 0=head xs) (null : m.regs 3=.nil) :
    ∃ n : Memory, ∃ ids, Trace (machine blocks) (At 0 m) (At 2 n) (7*xs.length+1) (m.heap.keys.card+xs.length) ∧
      Allocated base n.heap ids ∧ Nodes Publish.program n.heap (n.regs 2) ids ((xs.map Cell.addr).reverse++acc) := by
  induction xs generalizing m ns acc with
  | nil =>
    have seg := block blocks (b:=0) (dst:=2) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,cur,head,null])
    exact ⟨m,ns,by simpa [blocks] using seg,built,by simpa using nodes⟩
  | cons q qs ih =>
    obtain ⟨r,lk,_,next,_,rest⟩ := s
    have live := built.lookup lk
    have fr := m.fresh_absent
    have ne : q.addr ≠ m.fresh := fun eq => fr (eq ▸ Finmap.mem_of_lookup_eq_some live)
    let row : Fin 9 → Word := Function.update (Function.update (fun _ => .nil) 0 (.ptr q.addr)) 1 (m.regs 2)
    let heap := m.heap.insert m.fresh row
    let k : Memory := ⟨Function.update (Function.update (Function.update m.regs 6 (.ptr m.fresh)) 2 (.ptr m.fresh)) 0 (head qs),heap⟩
    have a := block blocks (b:=0) (dst:=1) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,cur,head,null])
    have b := block blocks (b:=1) (dst:=0) (m:=m) (n:=k)
      (by simp [blocks,runOps,Op.apply,change,cur,head,ne,live,Finmap.lookup_insert_of_ne,Finmap.insert_insert,
        row,heap,k,Function.update,next]) rfl
    have step : Trace (machine blocks) (At 0 m) (At 0 k) 7 (m.heap.keys.card+1) := by
      simpa [blocks,Op.allocations] using a.then_ b
    have bs : Allocated base k.heap (m.fresh::ns) := built.push _ _ fr
    have out : Nodes Publish.program k.heap (k.regs 2) (m.fresh::ns) (q.addr::acc) := by
      change Nodes Publish.program heap (.ptr m.fresh) _ _
      apply Nodes.cons (record:=row) (by simp [heap]) (by change row 0=_; simp [row,Function.update])
      change Nodes Publish.program heap (row 1) _ _
      simpa [row] using extend_nodes fr row nodes
    obtain ⟨n,ids,go,done_,final_⟩ := ih rest k _ _ bs out (by simp [k]) (by simp [k,Function.update,null])
    have size : k.heap.keys.card=m.heap.keys.card+1 := by simp [k,heap,insertKeys,Finset.card_insert_of_notMem fr]
    refine ⟨n,ids,(step.then_ go).weaken ?_ ?_,done_,by simpa using final_⟩
    · simp only [List.length_cons]; omega
    · simp only [size,List.length_cons]; omega

end DCH.Merger.Physical.OutputMachine

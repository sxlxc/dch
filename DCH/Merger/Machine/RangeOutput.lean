module

public import DCH.Merger.Machine.PublicSplice
public import DCH.Merger.Machine.Deterministic
import Mathlib.Tactic

/-! Transfer exactly the shells of a contiguous source range to its caller.
Walking predecessor links and prepending each locator publishes increasing
order. The two old bounding guards are never emitted. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.RangeOutput
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open Publish (Allocated)

def blocks (b : Fin 3) : Block (Fin 3) :=
  match b.val with
  | 0 => ⟨[],.equal 0 3 2 1⟩
  | 1 => ⟨[.allocate 6,.put ⟨6,0,0⟩,.put ⟨6,1,2⟩,.copy 6 2,.read 0 8 0],.go 0⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 3) (m : Memory) := state blocks (entry blocks b) m

theorem list_extends {N : ℕ} {code : Link.Bytecode N} {start : Fin N} {h k : Storage} (ex : Extends h k)
    {p ns xs} (s : Nodes (standard code start) h p ns xs) : Nodes (standard code start) k p ns xs := by
  induction s with
  | nil => exact .nil
  | cons live words _ rest => exact .cons (ex _ _ live) words rest

theorem run {N : ℕ} {code : Link.Bytecode N} {start : Fin N} (xs : List ℕ) (guard : Word) (base : Storage)
    (source : Links base 8 xs guard) (apart : ∀ i∈xs, Word.ptr i≠guard)
    (m : Memory) (ns acc : List ℕ) (built : Allocated base m.heap ns)
    (nodes : Nodes (standard code start) m.heap (m.regs 2) ns acc) (cur : m.regs 0=nextAt xs guard) (end_ : m.regs 3=guard) :
    ∃ n : Memory, ∃ ids, Trace (machine blocks) (At 0 m) (At 2 n) (7*xs.length+1) (m.heap.keys.card+xs.length) ∧
      Allocated base n.heap ids ∧ Nodes (standard code start) n.heap (n.regs 2) ids (xs.reverse++acc) ∧ n.regs 9=m.regs 9 := by
  induction xs generalizing m ns acc with
  | nil =>
    have seg := block blocks (b:=0) (dst:=2) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,cur,nextAt,end_])
    exact ⟨m,ns,by simpa [blocks] using seg,built,by simpa using nodes,rfl⟩
  | cons q qs ih =>
    obtain ⟨row,lk,tail⟩ := fetch source.1
    have live := built.lookup lk
    have fr := m.fresh_absent
    have ne : q≠m.fresh := fun eq => fr (eq ▸ Finmap.mem_of_lookup_eq_some live)
    let pair : Fin 9 → Word := Function.update (Function.update (fun _ => .nil) 0 (.ptr q)) 1 (m.regs 2)
    let k : Memory := ⟨Function.update (Function.update (Function.update m.regs 6 (.ptr m.fresh)) 2 (.ptr m.fresh)) 0 (nextAt qs guard),
      m.heap.insert m.fresh pair⟩
    have a := block blocks (b:=0) (dst:=1) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,cur,nextAt,end_,apart q List.mem_cons_self])
    have b := block blocks (b:=1) (dst:=0) (m:=m) (n:=k)
      (by simp [blocks,runOps,Op.apply,change,cur,nextAt,ne,live,Finmap.lookup_insert_of_ne,Finmap.insert_insert,
        pair,k,Function.update,tail]) rfl
    have step : Trace (machine blocks) (At 0 m) (At 0 k) 7 (m.heap.keys.card+1) := by
      simpa [blocks,Op.allocations] using a.then_ b
    have ex := Extends.insert m.heap m.fresh pair fr
    have out : Nodes (standard code start) k.heap (k.regs 2) (m.fresh::ns) (q::acc) := by
      change Nodes (standard code start) (m.heap.insert m.fresh pair) (.ptr m.fresh) _ _
      apply Nodes.cons (record:=pair) (by simp) (by change pair 0=_; simp [pair,Function.update])
      change Nodes (standard code start) _ (pair 1) ns acc
      simpa [pair] using list_extends ex nodes
    obtain ⟨n,ids,go,done_,final_,root⟩ := ih source.2 (fun i hi => apart i (.tail _ hi)) k _ _ (.push built _ _ fr) out
      (by simp [k]) (by simp [k,Function.update,end_])
    have size : k.heap.keys.card=m.heap.keys.card+1 := by simp [k,insertKeys,Finset.card_insert_of_notMem fr]
    refine ⟨n,ids,(step.then_ go).weaken ?_ ?_,done_,by simpa using final_,by simpa [k,Function.update] using root⟩
    · simp only [List.length_cons]; omega
    · simp only [size,List.length_cons]; omega

end DCH.Merger.Physical.RangeOutput

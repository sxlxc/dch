module

public import DCH.Merger.Machine.RetainedTest
import Mathlib.Tactic

/-! Reinsert an identical coordinate using its new caller base while
maintaining the address of its old source shell. A protected second
owner prevents releasing a base that another occurrence still needs. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DCH.Merger.Physical.Rebase
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice

def blocks (b : Fin 4) : Block (Fin 4) :=
  match b.val with
  | 0 => ⟨[.read 0 0 3,.read 1 0 4,.put ⟨0,0,4⟩,.release 1,.clear 2],.equal 3 4 3 1⟩
  | 1 => ⟨[],.equal 3 7 3 2⟩
  | 2 => ⟨[.release 3],.go 3⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 4) (m : Memory) := state blocks (entry blocks b) m

abbrev keepBase (q x : Cell) (protected_ : Option ℕ) := q.base=x.base ∨ protected_=some q.base

def renew (h : Storage) (q x : Cell) (protected_ : Option ℕ) : Storage :=
  let k := (setField h q.addr 0 (.ptr x.base)).erase x.addr
  if keepBase q x protected_ then k else k.erase q.base

def output (m : Memory) (q x : Cell) (protected_ : Option ℕ) : Memory :=
  ⟨Function.update (Function.update (Function.update m.regs 3 (.ptr q.base)) 4 (.ptr x.base)) 2 .nil,
    renew m.heap q x protected_⟩

theorem run (m : Memory) (q x : Cell) (protected_ : Option ℕ) (old : HasPayload m.heap q) (new_ : HasPayload m.heap x)
    (p : m.regs 0=.ptr q.addr) (a : m.regs 1=.ptr x.addr) (other : m.regs 7=ptr protected_) :
    Trace (machine blocks) (At 0 m) (At 3 (output m q x protected_)) 9 m.heap.keys.card := by
  obtain ⟨r,lk,v⟩ := fetch old.1
  obtain ⟨s,la,w⟩ := fetch new_.1
  have live : x.addr∈setField m.heap q.addr 0 (.ptr x.base) := by
    apply Finmap.mem_keys.mp; rw [set_keys]; exact Finmap.mem_of_lookup_eq_some la
  let n : Memory := ⟨Function.update (Function.update (Function.update m.regs 3 (.ptr q.base)) 4 (.ptr x.base)) 2 .nil,
    (setField m.heap q.addr 0 (.ptr x.base)).erase x.addr⟩
  have step (dst : Fin 4) (test : Jump.target (blocks 0).2 n=some dst) : Trace (machine blocks) (At 0 m) (At dst n) 6 m.heap.keys.card := by
    have loop := block blocks (b:=0) (dst:=dst) (m:=m) (n:=n)
      (by simp [blocks,runOps,Op.apply,change,p,a,lk,v,la,w,Function.update,n,setField,
        show x.addr∈m.heap from Finmap.mem_of_lookup_eq_some la]) test
    simpa [blocks,Op.allocations] using loop
  have sz : n.heap.keys.card≤m.heap.keys.card := by
    simp only [n,Finmap.keys_erase,set_keys]; exact Finset.card_le_card (Finset.erase_subset ..)
  by_cases eq : q.base=x.base
  · have hit := step 3 (by simp [blocks,Jump.target,n,Function.update,eq])
    simpa only [output,renew,keepBase,eq,true_or,ite_true,n] using hit.weaken (show 6≤9 by decide) le_rfl
  · have init := step 1 (by simp [blocks,Jump.target,n,Function.update,eq])
    have peq : Word.ptr q.base=ptr protected_ ↔ protected_=some q.base := by cases protected_ <;> simp [ptr,eq_comm]
    by_cases keep : protected_=some q.base
    · have test := block blocks (b:=1) (dst:=3) (m:=n) (n:=n) rfl (by simp [blocks,Jump.target,n,Function.update,other,keep,ptr])
      have both := init.then_ test
      have out : Trace (machine blocks) (At 0 m) (At 3 n) 9 m.heap.keys.card := both.weaken (by simp [blocks]) (by simp [blocks,sz])
      simpa [output,renew,keepBase,keep,n] using out
    · have test := block blocks (b:=1) (dst:=2) (m:=n) (n:=n) rfl (by simp [blocks,Jump.target,n,Function.update,other,peq,keep])
      have baseLive : q.base∈n.heap := by
        apply Finmap.mem_erase.mpr
        refine ⟨base_not_shell old.2 new_,Finmap.mem_keys.mp ?_⟩
        rw [set_keys]
        obtain ⟨_,lookup,_,_⟩ := old.2
        exact Finmap.mem_of_lookup_eq_some lookup
      have free := block blocks (b:=2) (dst:=3) (m:=n) (n:=output m q x protected_)
        (by have freeOK : q.base∈(setField m.heap q.addr 0 (.ptr x.base)).erase x.addr := baseLive
            simp [blocks,runOps,Op.apply,n,Function.update,output,renew,keepBase,eq,keep,freeOK]) rfl
      exact ((init.then_ test).then_ free).weaken (by simp [blocks]) (by simp [blocks,Op.allocations,sz])

end DCH.Merger.Physical.Rebase

module
public import DCH.Unified.Merger.DisjointCoreCreate.PayloadPath
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open FingerTree24Mut (Item)
open Splitter (Packet firstPtr values)
open SymbolicCreate (HeapSub)
namespace Payload

def entry (r : ℝ) (v : Loc) := (key r v,Word.ptr v.cache)

def push : Micro := .seqList [.read 0 3 0,.alloc 11,.write 11 7 9,
  .write 11 9 3,.write 11 1 10,.copy 11 10]
def emit : TieBookWrapper.Code := .seq 8 readKey (push.toRoutine 8)

variable {s : Mem} {f h : Heap} {v : Loc} {w : Word} {r : ℝ} {xs : List Item}

theorem sub (p : Packet f xs h) : HeapSub f h := by
  induction p with
  | nil => exact fun _ _ => id
  | @cons i _ g _ _ fr _ _ _ _ ih =>
    intro j row lk
    have e := ih _ _ lk
    have ne : j ≠ i.addr := fun a => fr (a ▸ Finmap.mem_of_lookup_eq_some e)
    exact (Finmap.lookup_insert_of_ne _ ne).trans e

theorem push_runs (pkt : Packet f xs s.heap) (head : s.reg 10 = firstPtr xs)
    (src : Source s.heap v w) (cur : s.reg 0 = .ptr v.addr)
    (idx : s.reg 9 = .scalar (key r v)) (pay : s.reg 3 = .ptr v.cache) :
    ∃ t i, (push.toRoutine 8).Runs s t 11 (s.size+1) ∧
      Packet f (i::xs) t.heap ∧ t.reg 10 = firstPtr (i::xs) ∧
      (i.key,i.payload) = entry r v ∧ t.reg 0 = w ∧ t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 := by
  obtain ⟨⟨_,lk,_,next_⟩,_⟩ := src
  let j := s.heap.keys.sup Nat.succ
  let i : Item := ⟨j,key r v,.ptr v.cache⟩
  let row : Row := Function.update (Function.update (Function.update (fun _ => Word.nil)
    7 (.scalar (key r v))) 9 (.ptr v.cache)) 1 (firstPtr xs)
  let t : Mem := ⟨(((s.put 0 w).put 11 (.ptr j)).put 10 (.ptr j)).reg,s.heap.insert j row⟩
  have ev : push.exec s = some t := by
    simp +decide [push,Step.seqList,Step.exec,Store.put,cur,lk,next_,idx,pay,head,t,row,j]
  exact ⟨t,i,(Step.sound _ _ ev).1,.cons pkt (fresh_notMem_heap _) rfl rfl rfl (by
      intro k l e;fin_cases k <;> simp +decide [row] at e ⊢),rfl,rfl,rfl,rfl,rfl⟩

theorem emit_runs (pkt : Packet f xs s.heap) (head : s.reg 10 = firstPtr xs)
    (src : Source f v w) (cur : s.reg 0 = .ptr v.addr) (b : s.reg 2 = .scalar r) :
    ∃ t i, emit.Runs s t 76 (s.size+1) ∧ Packet f (i::xs) t.heap ∧
      t.reg 10 = firstPtr (i::xs) ∧ (i.key,i.payload) = entry r v ∧
      t.reg 0 = w ∧ t.reg 1 = s.reg 1 ∧ t.reg 2 = .scalar r := by
  obtain ⟨u,one,hp,cache,k,keep,stop,rad,old⟩ := readKey_runs (src.mono (sub pkt)) cur b
  obtain ⟨t,i,two,p,z,a,l,d,e⟩ := push_runs (s:=u) (hp.symm ▸ pkt) (old.trans head)
    (by rw [hp];exact src.mono (sub pkt)) (keep.trans cur) k cache
  have sz := one.output_size
  exact ⟨_,_,(Routine.seq_runs 8 one two).mono le_rfl (by omega),p,z,a,l,d.trans stop,
    e.trans (rad.trans b)⟩

end Payload
end DCH.Unified.Merger.DisjointCoreCreate

module

public import DCH.JoinDelete.CountedLeaf
import Mathlib.Tactic

/-! MakeSet allocates the stable point base, the leaf header, and its sole
occurrence separately. A subsequent deletion can empty the leaf while
retaining the header and the caller's stable base. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.Singleton
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical

def allocs := Fragment.straight [.allocate 2,.allocate 3,.allocate 4]
def newRows : Routine 10 9 := ⟨allocs.length,allocs.first,allocs.code⟩
def baseFields : Code := ops [.write 3 0 0,.write 3 1 1,.write 3 2 2,.write 3 4 3,.write 3 5 4,.write 3 6 4]
def slotFields : Code := ops [.write 4 0 3,.write 4 2 2]
def rootFields : Code := ops [.assignment (.constant 1 5),.write 2 1 4,.write 2 8 4,.write 2 2 5]
def program : Routine 16 9 := .seq 0 (newRows.bank 6) ((baseFields.seq (slotFields.seq rootFields)).code 0)

def blank : Fin 9→Word := fun _ => .nil
def baseRecord (p : Point) (root base slot : ℕ) := Function.update (baseRow p base root (some slot) true true) 6 (.ptr slot)
def slotRecord (root base : ℕ) := Function.update (Function.update blank 0 (.ptr base)) 2 (.ptr root)
def rootRecord (slot : ℕ) := Function.update (Function.update (Function.update blank 1 (.ptr slot)) 8 (.ptr slot)) 2 (.scalar 1)

structure Ready (h : Storage) (root base slot : ℕ) (p : Point) : Prop where
  distinct : [root,base,slot].Nodup
  header : h.lookup root=some (rootRecord slot)
  point : h.lookup base=some (baseRecord p root base slot)
  occurrence : h.lookup slot=some (slotRecord root base)

theorem Ready.thread {h root base slot p} (ok : Ready h root base slot p) : Thread h root [⟨slot,base,p⟩] := by
  have notSame : root≠slot := fun eq => (List.nodup_cons.mp ok.distinct).1 (by simp [eq])
  refine ⟨⟨?_,?_,trivial⟩,⟨?_,?_,trivial⟩,by simpa using notSame,_,ok.occurrence,rfl,rfl,⟨_,ok.point,rfl,rfl⟩,trivial⟩ <;>
    simp [FingerTree.Code.read,ok.header,ok.occurrence,rootRecord,slotRecord,blank,nextAt,Function.update]

theorem Ready.count {h root base slot p} (ok : Ready h root base slot p) :
    FingerTree.Code.read h root 2=some (.scalar 1) := by simp [FingerTree.Code.read,ok.header,rootRecord]

private def alloc (m : Memory) (r : Fin 10) : Memory := ⟨Function.update m.regs r (.ptr m.fresh),m.heap.insert m.fresh blank⟩
private theorem alloc_keys (m : Memory) (r : Fin 10) : (alloc m r).heap.keys=insert m.fresh m.heap.keys := insertKeys ..
theorem program_runs (m : Mem) (p : Point) (x : m.reg 0=.scalar p.1) (y : m.reg 1=.scalar p.2) :
    ∃ n root base slot,program.Runs m n 31 (m.size+3) ∧ Ready n.heap root base slot p ∧ Extends m.heap n.heap ∧
      n.heap.keys=insert slot (insert base (insert root m.heap.keys)) ∧ (∀ i∈[root,base,slot],i∉m.heap.keys) ∧
      n.reg 2=.ptr root ∧ n.reg 3=.ptr base ∧ n.reg 4=.ptr slot := by
  let s : Memory := ⟨(Store.base (K:=6) m).reg,m.heap⟩
  let u := alloc s 2
  let k := alloc u 3
  let z := alloc k 4
  let root := s.fresh
  let base := u.fresh
  let slot := k.fresh
  have inU : root∈u.heap.keys := by simp [u,alloc_keys,root]
  have inK : root∈k.heap.keys := by simp [k,alloc_keys,inU]
  have baseK : base∈k.heap.keys := by simp [k,alloc_keys,base]
  have ab : root≠base := fun eq => u.fresh_absent (show base∈u.heap.keys from eq ▸ inU)
  have ac : root≠slot := fun eq => k.fresh_absent (show slot∈k.heap.keys from eq ▸ inK)
  have bc : base≠slot := fun eq => k.fresh_absent (show slot∈k.heap.keys from eq ▸ baseK)
  have oldR : root∉m.heap.keys := s.fresh_absent
  have oldB : base∉m.heap.keys := fun yes => u.fresh_absent (alloc_keys s 2 ▸ Finset.mem_insert_of_mem yes)
  have oldS : slot∉m.heap.keys := fun yes => k.fresh_absent (alloc_keys u 3 ▸ Finset.mem_insert_of_mem (alloc_keys s 2 ▸ Finset.mem_insert_of_mem yes))
  have init : runOps s [.allocate 2,.allocate 3,.allocate 4]=some z := rfl
  have setup : newRows.Runs (Store.base (K:=6) m) ⟨z.regs,z.heap⟩ 4 (m.size+3) := by
    have part : allocs.Runs s z 4 (s.heap.keys.card+3) := by simpa [allocs,Op.allocations] using Fragment.straight_run init
    exact ⟨allocs.last,allocs.halt,part⟩
  let w := (⟨z.regs,z.heap⟩ : Store 10 9).extend (Store.extra (R:=10) (K:=6) m)
  have start := newRows.bank_runs (Store.extra (R:=10) (K:=6) m) setup
  rw [Store.extend_base] at start
  have root_ : w.reg 2=.ptr root := by change z.regs 2=_;simp [z,k,u,alloc,root,Function.update]
  have base_ : w.reg 3=.ptr base := by change z.regs 3=_;simp [z,k,alloc,base,Function.update]
  have slot_ : w.reg 4=.ptr slot := by change z.regs 4=_;simp [z,alloc,slot]
  have xx : w.reg 0=.scalar p.1 := x
  have yy : w.reg 1=.scalar p.2 := y
  have initial : w.heap=((m.heap.insert root blank).insert base blank).insert slot blank := rfl
  have lr : w.heap.lookup root=some blank := by simp [initial,ab,ac,Finmap.lookup_insert_of_ne]
  have lb : w.heap.lookup base=some blank := by simp [initial,bc,Finmap.lookup_insert_of_ne]
  have ls : w.heap.lookup slot=some blank := by simp [initial]
  let hb := w.heap.insert base (baseRecord p root base slot)
  let hs := hb.insert slot (slotRecord root base)
  let h := hs.insert root (rootRecord slot)
  let bstore : Mem := ⟨w.reg,hb⟩
  let sstore : Mem := ⟨w.reg,hs⟩
  let n : Mem := ⟨(w.put 5 (.scalar 1)).reg,h⟩
  have vb : Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update blank 0 (.scalar p.1)) 1 (.scalar p.2)) 2 (.ptr root)) 4 (.ptr base)) 5 (.ptr slot)) 6 (.ptr slot)=
      baseRecord p root base slot := by funext j;fin_cases j <;> rfl
  have initB : baseFields.exec w=some bstore := by
    simp [baseFields,ops,Script.exec,Atom.exec,base_,root_,slot_,xx,yy,lb,Finmap.insert_insert,vb,bstore,hb]
  have ls' : hb.lookup slot=some blank := (Finmap.lookup_insert_of_ne _ bc.symm).trans ls
  have initS : slotFields.exec bstore=some sstore := by
    simp [slotFields,ops,Script.exec,Atom.exec,bstore,sstore,slot_,root_,base_,ls',Finmap.insert_insert,hs,slotRecord]
  have lr' : hs.lookup root=some blank := (Finmap.lookup_insert_of_ne _ ac).trans ((Finmap.lookup_insert_of_ne _ ab).trans lr)
  have initR : rootFields.exec sstore=some n := by
    simp [rootFields,ops,Script.exec,Atom.exec,Assignment.eval,sstore,n,h,root_,slot_,lr',Finmap.insert_insert,rootRecord,Store.put,Function.update]
  have finish : (baseFields.seq (slotFields.seq rootFields)).exec w=some n := by simp [Script.exec,initB,initS,initR]
  have newKeys : h.keys=insert slot (insert base (insert root m.heap.keys)) := by
    have bi := Finmap.mem_of_lookup_eq_some lb
    have si := Finmap.mem_of_lookup_eq_some ls'
    have ri := Finmap.mem_of_lookup_eq_some lr'
    change (hs.insert root _).keys=_
    rw [insertKeys,Finset.insert_eq_of_mem ri]
    change (hb.insert slot _).keys=_
    rw [insertKeys,Finset.insert_eq_of_mem si]
    change (w.heap.insert base _).keys=_
    rw [insertKeys,Finset.insert_eq_of_mem bi,initial,insertKeys,insertKeys,insertKeys]
  have ready : Ready h root base slot p := ⟨by simp [ab,ac,bc],Finmap.lookup_insert ..,
    by simp [h,hs,hb,Finmap.lookup_insert_of_ne,ab.symm,bc],by simp [h,hs,ac.symm,Finmap.lookup_insert_of_ne]⟩
  refine ⟨n,root,base,slot,(Routine.seq_runs 0 start ((baseFields.seq (slotFields.seq rootFields)).sound 0 finish).1).mono ?_ ?_,
    ready,?_,newKeys,by simp [oldR,oldB,oldS],?_,?_,?_⟩
  · decide
  · have size := setup.output_size
    change max (m.size+3) w.size≤m.size+3;exact max_le le_rfl size
  · intro i row lk
    have old := Finmap.mem_of_lookup_eq_some lk
    have nr : i≠root := fun eq => oldR (eq ▸ old)
    have nb : i≠base := fun eq => oldB (eq ▸ old)
    have ns : i≠slot := fun eq => oldS (eq ▸ old)
    simpa [n,h,hs,hb,initial,Finmap.lookup_insert_of_ne,nr,nb,ns] using lk
  all_goals simp [n,Store.put,Function.update,root_,base_,slot_]

end DCH.JoinDelete.Physical.Singleton

module

public import DCH.JoinDelete.LocatorRetire
public import DCH.JoinDelete.ExtractorSources
import Mathlib.Tactic

/-! Release both private source spines in addition to a recreated merger's
handles and headers. The forest occurrence lists occupy distinct rows. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.Reclaim
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical

def holdSources : Code := ops [.read 9 3 13,.read 13 1 13,.read 9 4 14,.read 14 1 14]
def startSource (r : Fin 16) : Code := ops [.assignment (.copy r 0),.assignment (.clear 1)]
def drain : Routine 10 9 := ⟨(LocatorStack.walkAlong 1).length,(LocatorStack.walkAlong 1).first,(LocatorStack.walkAlong 1).code⟩
def source (r : Fin 16) : Routine 16 9 := .seq 0 ((startSource r).code 0) (drain.bank 6)
def owned : Routine 16 9 := .seq 0 (holdSources.code 0) (.seq 0 (program.bank 6) (.seq 0 (source 13) (source 14)))

private theorem source_runs (r : Fin 16) (m : Mem) (xs : List ℕ) (links : Links m.heap 1 xs .nil)
    (nd : xs.Nodup) (head_ : m.reg r=nextAt xs .nil) :
    ∃ n,(source r).Runs m n (6*xs.length+6) m.size ∧ n.heap=erased m.heap xs ∧
      ∀ j : Fin 16,10≤j.val → n.reg j=m.reg j := by
  let u := (m.put 0 (nextAt xs .nil)).put 1 .nil
  have init : (startSource r).exec m=some u := by simp [startSource,ops,Script.exec,Atom.exec,Assignment.eval,head_,u]
  obtain ⟨k,go,heap⟩ := LocatorStack.walkAlong_runs 1 xs (⟨(Store.base (K:=6) u).reg,u.heap⟩ : Memory) links nd
    (by simp [u,Store.base,Store.put,Function.update]) (by simp [u,Store.base,Store.put])
  let z : ExtractorMove.Local := ⟨k.regs,k.heap⟩
  have native : drain.Runs (Store.base (K:=6) u) z (6*xs.length+1) m.size :=
    ⟨(LocatorStack.walkAlong 1).last,(LocatorStack.walkAlong 1).halt,go⟩
  have ext := drain.bank_runs (Store.extra (R:=10) (K:=6) u) native
  rw [Store.extend_base] at ext
  refine ⟨_,(Routine.seq_runs 0 ((startSource r).sound 0 init).1 ext).mono (by change 4+1+(6*xs.length+1)≤_;omega) (max_self _).le,heap,?_⟩
  intro j hj
  fin_cases j <;> first | exact False.elim (of_decide_eq_false (by decide) hj) | rfl

theorem ready_registers {m : Memory} {I dir l r A B es} (ready : SharedHandle.Creation.Ready m I dir l r A B es)
    (regs : Registers) (root : regs 9=.ptr dir) : SharedHandle.Creation.Ready ⟨regs,m.heap⟩ I dir l r A B es :=
  {ready with roots := {ready.roots with current:=root}}

theorem owned_runs (m : Mem) {I dir l r A B es}
    (ready : SharedHandle.Creation.Ready ⟨(Store.base (K:=6) m).reg,m.heap⟩ I dir l r A B es)
    (unique : ((A++B).map Cell.point).Nodup) :
    let loc := SharedHandle.Alignment.locate es
    let gone := privateRows dir l r loc A B++SharedHandle.Alignment.addresses A B
    ∃ n,owned.Runs m n (12*(A.length+B.length)+49) m.size ∧ n.heap=erased m.heap gone ∧
      n.size+gone.toFinset.card=m.size ∧ (∀ i,n.heap.lookup i=if i∈gone then none else m.heap.lookup i) ∧
      n.reg 10=m.reg 10 ∧ n.reg 11=m.reg 11 ∧ n.reg 12=m.reg 12 ∧ n.reg 15=m.reg 15 := by
  let loc := SharedHandle.Alignment.locate es
  let first := privateRows dir l r loc A B
  let sh := SharedHandle.Alignment.addresses A B
  have lok : FingerTree.Code.read m.heap l 1=some (head A) := by cases A <;> exact ready.roots.leftSource.forward.1
  have rok : FingerTree.Code.read m.heap r 1=some (head B) := by cases B <;> exact ready.roots.rightSource.forward.1
  obtain ⟨drow,dl,gl⟩ := fetch ready.roots.leftHeader
  have gr := by simpa [FingerTree.Code.read,dl] using ready.roots.rightHeader
  obtain ⟨a,al,ha⟩ := fetch lok
  obtain ⟨b,bl,hb⟩ := fetch rok
  let u := (((m.put 13 (.ptr l)).put 13 (head A)).put 14 (.ptr r)).put 14 (head B)
  have root : m.reg 9=.ptr dir := ready.roots.current
  have save : holdSources.exec m=some u := by simp [holdSources,ops,Script.exec,Atom.exec,root,dl,gl,gr,al,bl,ha,hb,u,Store.put,Function.update]
  obtain ⟨k,free_,oldHeap,oldSize,remaining⟩ := program_runs (Store.base (K:=6) u) (ready_registers ready _ root) unique
  let w := k.extend (Store.extra (R:=10) (K:=6) u)
  have native := program.bank_runs (Store.extra (R:=10) (K:=6) u) free_
  rw [Store.extend_base] at native
  have no (i : ℕ) (hi : i∈sh) : i∉first := by
    intro erased_
    rcases List.mem_append.mp erased_ with handle|header
    · obtain ⟨c,hc,name⟩ := List.mem_map.mp handle
      change SharedHandle.Alignment.locate es c.point=i at name
      exact ready.indexed.separate _ (List.mem_map_of_mem hc) (name.symm ▸ hi)
    · apply ready.reserved (a:=i) _ (List.mem_append_left _ hi)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at header ⊢
      tauto
  have nodes : (A.map Cell.addr++B.map Cell.addr).Nodup := by simpa [SharedHandle.Alignment.addresses] using ready.shells
  have as_ := (List.nodup_append.mp nodes).2.2
  have kept (i : ℕ) (mem : i∈sh) : w.heap.lookup i=m.heap.lookup i := by
    change k.heap.lookup i=m.heap.lookup i
    exact (remaining i).trans (ite_eq_right (no i mem))
  have sideA : Links w.heap 1 (A.map Cell.addr) .nil := (chain_fields ready.roots.leftSource.cells).copy
    (fun i hi => by simp [FingerTree.Code.read,kept i (by simpa [sh,SharedHandle.Alignment.addresses] using List.mem_append_left (B.map Cell.addr) hi)])
  have sideB : Links w.heap 1 (B.map Cell.addr) .nil := (chain_fields ready.roots.rightSource.cells).copy
    (fun i hi => by simp [FingerTree.Code.read,kept i (by simpa [sh,SharedHandle.Alignment.addresses] using List.mem_append_right (A.map Cell.addr) hi)])
  obtain ⟨v,clearA,heapA,carry⟩ := source_runs 13 w _ sideA ready.roots.leftSource.cells.nodup
    (by change u.reg 13=_;simp [u,Store.put,Function.update];cases A <;> rfl)
  have bLinks := sideB.copy (k:=v.heap) fun i hi => by
    have neq : i∉A.map Cell.addr := fun bad => as_ _ bad _ hi rfl
    simp [heapA,erased,FingerTree.Code.read,MergerOutput.erased_lookup,neq]
  obtain ⟨z,clearB,heapB,keepB⟩ := source_runs 14 v _ bLinks ready.roots.rightSource.cells.nodup
    ((carry 14 (by decide)).trans (by change u.reg 14=_;simp [u,Store.put];cases B <;> rfl))
  have finalHeap : z.heap=erased m.heap (first++sh) := by
    rw [heapB,heapA]
    change erased (erased k.heap _) _=_
    rw [oldHeap];simp [first,sh,erased,loc,u,Store.put,Store.base]
  have members : (first++sh).toFinset⊆m.heap.keys := by
    intro i hi
    rcases List.mem_append.mp (List.mem_toFinset.mp hi) with handle|cell
    · change k.heap.keys.card+first.toFinset.card=m.heap.keys.card at oldSize
      change k.heap=erased m.heap first at oldHeap
      rw [oldHeap,erase_keys] at oldSize
      have parts := Finset.card_sdiff_add_card_inter m.heap.keys first.toFinset
      have equal : m.heap.keys∩first.toFinset=first.toFinset :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact (Finset.mem_inter.mp (equal ▸ List.mem_toFinset.mpr handle)).1
    · rcases List.mem_append.mp (by simpa [sh,SharedHandle.Alignment.addresses] using cell : i∈A.map Cell.addr++B.map Cell.addr) with ha|hb
      · exact ready.roots.leftSource.cells.live _ ha
      · exact ready.roots.rightSource.cells.live _ hb
  have wSize : w.size≤m.size := native.output_size
  have vSize := clearA.output_size
  have run := Routine.seq_runs 0 (holdSources.sound 0 save).1 (Routine.seq_runs 0 native (Routine.seq_runs 0 clearA clearB))
  refine ⟨z,run.mono ?_ ?_,finalHeap,?_,fun i => finalHeap ▸ MergerOutput.erased_lookup ..,
    (keepB 10 (by decide)).trans (carry 10 (by decide)),(keepB 11 (by decide)).trans (carry 11 (by decide)),
    (keepB 12 (by decide)).trans (carry 12 (by decide)),(keepB 15 (by decide)).trans (carry 15 (by decide))⟩
  · change 8+1+(6*(A.length+B.length)+26+1+(6*(A.map Cell.addr).length+6+1+(6*(B.map Cell.addr).length+6)))≤_
    simp only [List.length_map];omega
  · change max m.size (max m.size (max w.size v.size))≤_;omega
  · change z.heap.keys.card+_=_;rw [finalHeap,erase_keys];exact Finset.card_sdiff_add_card_eq_card members

end DCH.JoinDelete.Physical.Reclaim

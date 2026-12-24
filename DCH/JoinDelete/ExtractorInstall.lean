module

public import DCH.JoinDelete.ExtractorRenew
import Mathlib.Tactic

/-! Install a newly created extractor leaf under the permanent root slots.
A transferred output row becomes a leaf occurrence. Its stable base gains
an inverse leaf link. The former leaf occurrence, when present, is freed. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorInstall
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical

structure Binding where
  parent : ℕ
  leaf : ℕ
  base : ℕ
  handle : ℕ
  old : Option ℕ

def Binding.rows (e : Binding) := [e.parent,e.leaf,e.base]++e.old.toList

def headOf (field : Binding→ℕ) (xs : List Binding) := ptr (xs.head?.map field)

structure Before (h : Storage) (e : Binding) (nextParent nextLeaf : Word) : Prop where
  parentNext : FingerTree.Code.read h e.parent 1=some nextParent
  leafNext : FingerTree.Code.read h e.leaf 1=some nextLeaf
  base : FingerTree.Code.read h e.leaf 0=some (.ptr e.base)
  locator : FingerTree.Code.read h e.leaf 3=some (.ptr e.handle)
  old : FingerTree.Code.read h e.parent 5=some (ptr e.old)
  baseLive : e.base∈h.keys
  oldLive : ∀ i∈e.old,i∈h.keys

structure Installed (h : Storage) (e : Binding) (owner : ℕ) (prev : Word) : Prop where
  locator : FingerTree.Code.read h e.parent 3=some (.ptr e.handle)
  lower : FingerTree.Code.read h e.parent 5=some (.ptr e.leaf)
  upper : FingerTree.Code.read h e.leaf 4=some (.ptr e.parent)
  bottom : FingerTree.Code.read h e.leaf 5=some .nil
  owner_ : FingerTree.Code.read h e.leaf 2=some (.ptr owner)
  previous : FingerTree.Code.read h e.leaf 8=some prev
  index : FingerTree.Code.read h e.base 6=some (.ptr e.leaf)
  adopted : FingerTree.Code.read h e.base 2=some (.ptr owner)

def removeOld (h : Storage) : Option ℕ→Storage
  | none => h
  | some a => h.erase a

def realign (e : Binding) (owner : ℕ) (prev : Word) (p l b : Fin 9→Word) (h : Storage) :=
  let parent := Function.update (Function.update p 3 (.ptr e.handle)) 5 (.ptr e.leaf)
  let upper := Function.update (Function.update l 4 (.ptr e.parent)) 5 .nil
  let leaf := Function.update (Function.update upper 2 (.ptr owner)) 8 prev
  let base := Function.update (Function.update b 6 (.ptr e.leaf)) 2 (.ptr owner)
  (((removeOld h e.old).insert e.parent parent).insert e.leaf leaf).insert e.base base

def inspect : Code := ops [.read 0 0 4,.read 0 3 5,.read 15 5 6]
def free : Routine 16 9 := ⟨2,0,fun i => if i=0 then .release 6 1 else .halt⟩
def maybeFree : Routine 16 9 := .branch (.equal 6 1) (.skip ..) free
def writeRows : Code := ops [.write 15 3 5,.write 15 5 0,.write 0 4 15,.write 0 5 1,.write 0 2 11,.write 0 8 3,
  .write 4 6 0,.write 4 2 11]
def advance : Code := ops [.assignment (.copy 0 3),.read 0 1 0,.read 15 1 15]
def one : Routine 16 9 := .seq 0 (inspect.code 0) (.seq 0 maybeFree (.seq 0 (writeRows.code 0) (advance.code 0)))

private theorem maybeFree_runs (m : Mem) (old : Option ℕ) (pointer : m.reg 6=ptr old) (null : m.reg 1=.nil)
    (live : ∀ i∈old,i∈m.heap.keys) : maybeFree.Runs m ⟨m.reg,removeOld m.heap old⟩ 2 m.size := by
  cases old with
  | none =>
    have same : (Comparison.equal 6 1).target m=some true := by simp [Comparison.target,pointer,null,ptr]
    exact (Routine.branch_runs (P:=.skip ..) (Q:=free) same (Routine.skip_runs m)).mono (by decide) (max_self _).le
  | some i =>
    have key := live i rfl
    have go : (Comparison.equal 6 1).target m=some false := by simp [Comparison.target,pointer,null,ptr]
    let n : Mem := ⟨m.reg,m.heap.erase i⟩
    have st : free.machine.step (free.state free.first m)=some (free.state (1 : Fin 2) n) := by
      simp [free,Routine.machine,Routine.state,PointerMachine.step,pointer,ptr,Finmap.mem_keys.mp key,n]
    have tick : free.Runs m n 1 m.size := by
      refine ⟨(1 : Fin 2),rfl,(Flow.Trace.step st (.refl _)).weaken le_rfl ?_⟩
      change max m.heap.keys.card (m.heap.erase i).keys.card≤m.heap.keys.card;simp [Finmap.keys_erase,Finset.card_erase_le]
    exact (Routine.branch_runs (P:=.skip ..) (Q:=free) go tick).mono le_rfl (max_self _).le

private theorem afterLookup {h : Storage} {i old} (away : i∉old.toList) : (removeOld h old).lookup i=h.lookup i := by
  cases old with
  | none => rfl
  | some j => exact Finmap.lookup_erase_ne (by simpa using away)

theorem one_runs (m : Mem) (e : Binding) (owner : ℕ) (prev nextParent nextLeaf : Word)
    (before : Before m.heap e nextParent nextLeaf) (distinct : e.rows.Nodup)
    (leaf : m.reg 0=.ptr e.leaf) (parent : m.reg 15=.ptr e.parent) (null : m.reg 1=.nil)
    (prior : m.reg 3=prev) (atOwner : m.reg 11=.ptr owner) :
    ∃ n,one.Runs m n 35 m.size ∧ Installed n.heap e owner prev ∧
      n.reg 0=nextLeaf ∧ n.reg 15=nextParent ∧ n.reg 3=.ptr e.leaf ∧ n.reg 1=.nil ∧ n.reg 11=.ptr owner ∧
      n.reg 12=m.reg 12 ∧ n.reg 13=m.reg 13 ∧
      (∀ i∉e.rows,n.heap.lookup i=m.heap.lookup i) ∧ n.heap.keys=m.heap.keys\e.old.toList.toFinset ∧
      (∀ f,f≠3 → f≠5 → FingerTree.Code.read n.heap e.parent f=FingerTree.Code.read m.heap e.parent f) ∧
      (∀ i f,f=0 ∨ f=1 → i∉e.old.toList → FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) := by
  obtain ⟨p,lp,pnext⟩ := fetch before.parentNext
  obtain ⟨l,ll,lnext⟩ := fetch before.leafNext
  obtain ⟨b,lb⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp before.baseLive))
  have base := by simpa [FingerTree.Code.read,ll] using before.base
  have handle := by simpa [FingerTree.Code.read,ll] using before.locator
  have lower := by simpa [FingerTree.Code.read,lp] using before.old
  simp only [Binding.rows,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,not_or] at distinct
  obtain ⟨⟨pl,pb,po⟩,⟨lb',lo⟩,bo,_⟩ := distinct
  let u := ((m.put 4 (.ptr e.base)).put 5 (.ptr e.handle)).put 6 (ptr e.old)
  have peek : inspect.exec m=some u := by simp [inspect,ops,Script.exec,Atom.exec,leaf,parent,ll,lp,base,handle,lower,u,Store.put,Function.update]
  let k : Mem := ⟨u.reg,removeOld m.heap e.old⟩
  have unbind : maybeFree.Runs u k 2 m.size := maybeFree_runs u e.old (by simp [u,Store.put]) null before.oldLive
  have p0 : k.heap.lookup e.parent=some p := (afterLookup po).trans lp
  have l0 : k.heap.lookup e.leaf=some l := (afterLookup lo).trans ll
  have b0 : k.heap.lookup e.base=some b := (afterLookup bo).trans lb
  let h := realign e owner prev p l b m.heap
  let w : Mem := ⟨k.reg,h⟩
  have writes : writeRows.exec k=some w := by
    simp [writeRows,ops,Script.exec,Atom.exec,show k.reg 15=.ptr e.parent from parent,show k.reg 0=.ptr e.leaf from leaf,
      show k.reg 4=.ptr e.base from by simp [k,u,Store.put,Function.update],show k.reg 5=.ptr e.handle from by simp [k,u,Store.put,Function.update],
      show k.reg 1=.nil from null,show k.reg 11=.ptr owner from atOwner,show k.reg 3=prev from prior,p0,l0,b0,
      Finmap.lookup_insert_of_ne,Ne.symm pl,Ne.symm lb',Ne.symm pb,Finmap.insert_insert,w,h,realign,show removeOld m.heap e.old=k.heap from rfl]
  have localP : h.lookup e.parent=some (Function.update (Function.update p 3 (.ptr e.handle)) 5 (.ptr e.leaf)) := by
    simp [h,realign,Finmap.lookup_insert_of_ne,pl,pb]
  have localL : h.lookup e.leaf=some (Function.update (Function.update (Function.update (Function.update l 4 (.ptr e.parent)) 5 .nil) 2 (.ptr owner)) 8 prev) := by
    simp [h,realign,Finmap.lookup_insert_of_ne,lb']
  have localB : h.lookup e.base=some (Function.update (Function.update b 6 (.ptr e.leaf)) 2 (.ptr owner)) := Finmap.lookup_insert ..
  have state : Installed h e owner prev := by
    constructor <;> simp [FingerTree.Code.read,localP,localL,localB,Function.update]
  let n := ((w.put 3 (.ptr e.leaf)).put 0 nextLeaf).put 15 nextParent
  have move : advance.exec w=some n := by
    simp [advance,ops,Script.exec,Atom.exec,Assignment.eval,show w.reg 0=.ptr e.leaf from leaf,show w.reg 15=.ptr e.parent from parent,
      show w.heap=h from rfl,localL,localP,pnext,lnext,n,Store.put,Function.update]
  have keys : w.heap.keys=k.heap.keys := by
    change (((k.heap.insert e.parent _).insert e.leaf _).insert e.base _).keys=k.heap.keys
    have hp : e.parent∈k.heap.keys := Finmap.mem_of_lookup_eq_some p0
    have hl : e.leaf∈k.heap.keys := Finmap.mem_of_lookup_eq_some l0
    have hb : e.base∈k.heap.keys := Finmap.mem_of_lookup_eq_some b0
    simp only [insertKeys,Finset.insert_eq_of_mem hp,Finset.insert_eq_of_mem hl,Finset.insert_eq_of_mem hb]
  have sz : w.size=k.size := congrArg Finset.card keys
  have safe (i : ℕ) (hi : i∉e.rows) : h.lookup i=m.heap.lookup i := by
    simp only [Binding.rows,List.cons_append,List.nil_append,List.mem_cons,not_or] at hi
    simp [h,realign,Finmap.lookup_insert_of_ne,hi.1,hi.2.1,hi.2.2.1,afterLookup hi.2.2.2]
  refine ⟨n,(Routine.seq_runs 0 (inspect.sound 0 peek).1 (Routine.seq_runs 0 unbind (Routine.seq_runs 0 (writeRows.sound 0 writes).1
    (advance.sound 0 move).1))).mono (by decide) ?_,state,by simp [n,Store.put,Function.update],by simp [n,Store.put],by simp [n,Store.put,Function.update],
    null,atOwner,rfl,rfl,safe,?keys,?parentFields,?fields⟩
  · have less := unbind.output_size
    change max m.size (max m.size (max k.size w.size))≤_;omega
  case keys =>
    change w.heap.keys=m.heap.keys\_
    rw [keys];cases old : e.old <;> simp [k,removeOld,old,Finmap.keys_erase,Finset.sdiff_singleton_eq_erase]
  case parentFields =>
    intro f h3 h5
    change FingerTree.Code.read h e.parent f=_
    simp [FingerTree.Code.read,localP,lp,Function.update_of_ne h3,Function.update_of_ne h5]
  case fields =>
    intro i f choice notOld
    change FingerTree.Code.read h i f=_
    by_cases atP : i=e.parent
    · subst i;rcases choice with rfl|rfl <;> simp [FingerTree.Code.read,localP,lp,Function.update]
    by_cases atL : i=e.leaf
    · subst i;rcases choice with rfl|rfl <;> simp [FingerTree.Code.read,localL,ll,Function.update]
    by_cases atB : i=e.base
    · subst i;rcases choice with rfl|rfl <;> simp [FingerTree.Code.read,localB,lb,Function.update]
    have outside : i∉e.rows := by simp [Binding.rows,atP,atL,atB,notOld]
    simp [FingerTree.Code.read,safe i outside]

end DCH.JoinDelete.Physical.ExtractorInstall

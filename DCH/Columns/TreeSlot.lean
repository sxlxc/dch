module

public import DCH.Columns.TreeDescent
public import DCH.Machine.MakeRecord
import Mathlib.Tactic

/-! Commit an insertion at the slot exposed by key search. An equal key
retains its tree-node address. A missing key allocates one red leaf. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

theorem Stored.live {h : Heap 4} {t} (tree : Stored h t) : names t ⊆ h.keys := by
  induction tree with
  | nil => simp [names]
  | node read _ _ il ir =>
    simp only [names,Finset.insert_subset_iff,Finset.union_subset_iff]
    exact ⟨Finmap.mem_of_lookup_eq_some read,il,ir⟩

theorem Stack.live {h : Heap 4} {w fs} (frames : Stack h w fs) : stackNames fs ⊆ h.keys := by
  induction frames with
  | nil => simp [stackNames]
  | cons read sib _ _ _ _ ih =>
    simp only [stackNames,Crumb.names,Finset.union_subset_iff,Finset.insert_subset_iff]
    exact ⟨⟨Finmap.mem_of_lookup_eq_some read,sib.live⟩,ih⟩

def placed (p : Entry) : Tree → Tree
  | .nil => .node red .nil p .nil
  | .node c l v r => .node c l ⟨v.addr,p.data⟩ r

def leafSources (j : Fin 4) : Fin 16 :=
  match j.val with | 0 => 1 | 1 => 5 | _ => 15

def putSlot : Routine 16 4 :=
  .branch (.equal 0 15) (.seq 0 ((set 1 1 : Code).code 0) (MakeRecord.make 0 leafSources))
    ((Script.atom (.write 0 1 5) : Code).code 0)

theorem fresh_free (h : Heap 4) : MakeRecord.fresh h ∉ h.keys := fun hi =>
  Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)

def newRoot (s : Mem) : Entry := ⟨MakeRecord.fresh s.heap,s.reg 5⟩

structure SlotPost (s u : Mem) (t : Tree) {w} (fs : List Crumb) : Prop where
  root : u.reg 0=TreeMachine.root (placed (newRoot s) t)
  frames : Stack u.heap w fs
  head : u.reg 4=w
  tree : Stored u.heap (placed (newRoot s) t)
  separate : Separate (placed (newRoot s) t)
  apart : Disjoint (names (placed (newRoot s) t)) (stackNames fs)
  saved : ∀ j : Fin 16, 2≤j.val → u.reg j=s.reg j
  frame : ∀ i ∉ names t, i∈s.heap.keys → u.heap.lookup i=s.heap.lookup i
  retained : u.size ≤ s.size+1

theorem slot_runs (s : Mem) (t : Tree) (fs : List Crumb) (frames : Stack s.heap (s.reg 4) fs)
    (rep : Stored s.heap t) (sep : Separate t) (dis : Disjoint (names t) (stackNames fs)) (ptr : s.reg 0=root t)
    (null : s.reg 15=.nil) :
    ∃ u, putSlot.Runs s u 13 (s.size+1) ∧ SlotPost s u t (w:=s.reg 4) fs := by
  cases t with
  | nil =>
    let z := s.put 1 (.scalar 1)
    let u := MakeRecord.made z 0 leafSources
    let n := MakeRecord.fresh s.heap
    let v := newRoot s
    have prep : (set 1 1 : Code).exec s=some z := rfl
    have make := MakeRecord.make_runs z 0 leafSources (by intro j;fin_cases j <;> decide)
    have test : (Comparison.equal 0 15).target s=some true := by simp [Comparison.target,ptr,null,root]
    have commit := Routine.branch_runs (Q:=((Script.atom (.write 0 1 5) : Code).code 0)) test
      (Routine.seq_runs 0 (((set 1 1 : Code).sound 0 prep).1) make)
    have words : z.reg ∘ leafSources=record red .nil v .nil := by
      funext j;fin_cases j <;> first | rfl | exact null
    have heap : u.heap=s.heap.insert n (record red .nil v .nil) := by
      change s.heap.insert n (z.reg ∘ leafSources)=_;rw [words]
    have keep (i) (hi : i∈s.heap.keys) : u.heap.lookup i=s.heap.lookup i := heap ▸ Finmap.lookup_insert_of_ne _
      (fun eq => fresh_free _ (eq ▸ hi))
    have size : u.size≤s.size+1 := make.output_size
    refine ⟨u,commit.mono le_rfl (by change max s.size (max s.size (s.size+1))≤s.size+1;omega),
      ⟨rfl,frames.mono (fun i hi => keep _ (frames.live hi)),rfl,
       .node (heap ▸ Finmap.lookup_insert _) .nil .nil,?_,?_,?_,fun i _ => keep i,size⟩⟩
    · simp [placed,Separate,names]
    · simpa [placed,names,newRoot] using (fun hi => fresh_free _ (frames.live hi) : n∉stackNames fs)
    · intro j hj
      have n0 : j≠0 := by intro e;subst j;contradiction
      have n1 : j≠1 := by intro e;subst j;contradiction
      simp [u,MakeRecord.made,z,Store.put,n0,n1]
  | node c l v r =>
    obtain ⟨lk,hl,hr⟩ := stored_node (dir:=false) |>.mp rep
    let v' : Entry := ⟨v.addr,s.reg 5⟩
    let u : Mem := ⟨s.reg,s.heap.insert v.addr (record c l v' r)⟩
    have write : Function.update (record c l v r) 1 (s.reg 5)=record c l v' r := by
      funext j;fin_cases j <;> rfl
    have exec : (Script.atom (.write 0 1 5) : Code).exec s=some u := by
      change s.heap.lookup v.addr=some (record c l v r) at lk
      simp [Script.exec,Atom.exec,ptr,root,lk,u,write]
    obtain ⟨run,size⟩ := (Script.atom (.write 0 1 5) : Code).sound 0 exec
    have test : (Comparison.equal 0 15).target s=some false := by simp [Comparison.target,ptr,root,null]
    have rest := Routine.branch_runs (P:=Routine.seq 0 ((set 1 1 : Code).code 0) (MakeRecord.make 0 leafSources)) test run
    have keep (i) (hi : i≠v.addr) : u.heap.lookup i=s.heap.lookup i := Finmap.lookup_insert_of_ne _ hi
    have ⟨vl,vr,_,_,_⟩ := sep
    have member : v.addr ∈ names (.node c l v r) := by simp [names]
    exact ⟨u,rest.mono (by decide) (by omega),⟨ptr,frames.mono (fun i hi => keep i (fun eq =>
      Finset.disjoint_left.mp dis member (eq ▸ hi))),rfl,.node (Finmap.lookup_insert _)
      (hl.mono (fun i hi => keep i (fun eq => vl (eq ▸ hi)))) (hr.mono (fun i hi => keep i (fun eq => vr (eq ▸ hi)))),
      sep,dis,fun _ _ => rfl,fun i hi _ => keep i (fun eq => hi (eq ▸ member)),by omega⟩⟩

end DCH.Columns.TreeMachine

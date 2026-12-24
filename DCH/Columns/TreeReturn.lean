module

public import DCH.Columns.TreeCrumb
import Mathlib.Tactic

/-! Reassemble the entire reversed search path in place. The proof tracks
the sibling subtrees and suspended ancestors, including their disjointness
from the evolving result of the edit. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

def stackNames : List Crumb → Finset ℕ
  | [] => ∅
  | f::fs => f.names ∪ stackNames fs

inductive Stack (h : Heap 4) : Word → List Crumb → Prop
  | nil : Stack h .nil []
  | cons {f tail fs} (read : h.lookup f.parent.addr=some (f.record tail))
      (sibling : Stored h f.sibling) (sep : Separate f.sibling)
      (apart : f.parent.addr ∉ names f.sibling) (dis : Disjoint f.names (stackNames fs))
      (rest : Stack h tail fs) : Stack h (.ptr f.parent.addr) (f::fs)

theorem Stack.mono {h k : Heap 4} {w fs} (frames : Stack h w fs)
    (keep : ∀ i ∈ stackNames fs,k.lookup i=h.lookup i) : Stack k w fs := by
  induction frames with
  | nil => exact .nil
  | @cons f tail fs read sibling sep apart dis _ ih =>
    apply Stack.cons ((keep _ (by simp [stackNames,Crumb.names])).trans read)
      (sibling.mono (fun i hi => keep _ (by simp [stackNames,Crumb.names,hi]))) sep apart dis
    exact ih (fun i hi => keep _ (by simp [stackNames,hi]))

def recover : List Crumb → Tree → Tree
  | [],t => t
  | f::fs,t => recover fs (f.repair t)

theorem recover_names (fs : List Crumb) (t : Tree) : names (recover fs t)=stackNames fs∪names t := by
  induction fs generalizing t with
  | nil => simp [recover,stackNames]
  | cons f fs ih => rw [recover,ih,f.repair_keys,f.names_join,stackNames]; ac_rfl

def mark (r : Fin 16) : Code :=
  .seq (assign (.clear 11)) (.branch (.equal r 11) (set 10 1) (assign (.clear 10)))

def marked (s : Mem) (w : Word) := (s.put 11 .nil).put 10 (if w=.nil then .scalar 1 else .nil)

theorem mark_exec (s : Mem) (r : Fin 16) (nr : r≠11) : (mark r).exec s=some (marked s (s.reg r)) := by
  by_cases eq : s.reg r=.nil <;>
    simp [mark,Script.exec,Comparison.target,assign,Merger.Physical.BridgeCode.set,Atom.exec,Assignment.eval,
      marked,Store.put,nr,eq]

def active : Comparison 16 := .equal 10 11

theorem active_marked (s : Mem) (w : Word) : active.target (marked s w)=some (decide (w≠.nil)) := by
  by_cases eq : w=.nil <;> simp [active,Comparison.target,marked,Store.put,eq]

def returnBody : Code := .seq pop (mark 4)
def returnLoop : Routine 16 4 := .repeatWhile active 0 (returnBody.code 0)
def unwind : Routine 16 4 := .seq 0 ((mark 4).code 0) returnLoop

theorem return_runs (s : Mem) {fs w} (frames : Stack s.heap w fs) (t : Tree) (tree : Stored s.heap t)
    (sep : Separate t) (dis : Disjoint (names t) (stackNames fs)) (head : s.reg 4=w)
    (ptr : s.reg 0=root t) (flag : active.target s=some (decide (w≠.nil))) :
    ∃ u, returnLoop.Runs s u ((returnBody.cost+2)*fs.length+1) s.size ∧
      u.reg 0=root (recover fs t) ∧ Stored u.heap (recover fs t) ∧ Separate (recover fs t) ∧
      (∀ i ∉ stackNames fs ∪ names t,u.heap.lookup i=s.heap.lookup i) ∧
      (∀ j : Fin 16, 5≤j.val → j≠10 → j≠11 → u.reg j=s.reg j) := by
  induction fs generalizing s w t with
  | nil =>
    cases frames
    exact ⟨s,Routine.while_done (by simpa using flag),ptr,tree,sep,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  | cons f fs ih =>
    cases frames with
    | @cons _ tail _ read sib ds nv apart rest =>
      have dis' : Disjoint (names t) f.names ∧ Disjoint (names t) (stackNames fs) :=
        Finset.disjoint_union_right.mp dis
      have clean : Separate (f.join t) := by
        apply separate_node.mpr
        refine ⟨fun h => Finset.disjoint_left.mp dis'.1 h (by simp [Crumb.names]),nv,?_,sep,ds⟩
        exact dis'.1.mono_right (by intro i hi;simp [Crumb.names,hi])
      obtain ⟨z,ev,root,st,stored,keep,reg⟩ := pop_exec s f t tail read ptr head tree sib clean
      let m := marked z tail
      have mark_ := mark_exec z 4 (by decide)
      rw [st] at mark_
      have body : returnBody.exec s=some m := by simp only [returnBody,Script.exec,ev,Option.bind_some,mark_,m]
      obtain ⟨one,size⟩ := returnBody.sound 0 body
      have split : Disjoint (names (f.join t)) (stackNames fs) := by
        rw [f.names_join,Finset.disjoint_union_left];exact ⟨apart,dis'.2⟩
      have more := rest.mono (k:=m.heap) (fun i hi => keep i (fun key => Finset.disjoint_left.mp split key hi))
      obtain ⟨u,run,root',tree',sep',frame,regs⟩ := ih m more (f.repair t) stored (f.repair_separate t clean)
        (f.repair_keys t ▸ split) st root (active_marked z tail)
      have go : active.target s=some true := by simpa using flag
      have both := Routine.while_step go one run
      refine ⟨u,both.mono (by rw [List.length_cons,Nat.mul_succ];omega) (by simp [size]),root',tree',sep',?_,?_⟩
      · intro i outside
        simp only [stackNames,Finset.mem_union,not_or] at outside
        have no : i∉names (f.join t) := by simp [outside]
        exact (frame i (by simp [outside,f.repair_keys])).trans (keep _ no)
      · intro j hj n10 n11
        exact (regs _ hj n10 n11).trans (show m.reg j=s.reg j by simp [m,marked,Store.put,n10,n11,reg _ hj])

theorem unwind_runs (s : Mem) {fs w} (frames : Stack s.heap w fs) (t : Tree) (tree : Stored s.heap t)
    (sep : Separate t) (dis : Disjoint (names t) (stackNames fs)) (head : s.reg 4=w) (ptr : s.reg 0=root t) :
    ∃ u, unwind.Runs s u ((mark 4).cost+1+((returnBody.cost+2)*fs.length+1)) s.size ∧
      u.reg 0=root (recover fs t) ∧ Stored u.heap (recover fs t) ∧ Separate (recover fs t) ∧
      (∀ i ∉ stackNames fs ∪ names t,u.heap.lookup i=s.heap.lookup i) ∧
      (∀ j : Fin 16, 5≤j.val → j≠10 → j≠11 → u.reg j=s.reg j) := by
  have prep := mark_exec s 4 (by decide)
  rw [head] at prep
  obtain ⟨u,run,r,rep,d,keep,reg⟩ := return_runs (marked s w) frames t tree sep dis head ptr (active_marked s w)
  exact ⟨u,(Routine.seq_runs 0 (((mark 4).sound 0 prep).1) run).mono le_rfl (max_self _).le,
    r,rep,d,keep,fun j hj n10 n11 => (reg _ hj n10 n11).trans (by simp [marked,Store.put,n10,n11])⟩

end DCH.Columns.TreeMachine

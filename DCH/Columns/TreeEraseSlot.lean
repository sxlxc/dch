module

public import DCH.Columns.TreeEraseReturn
public import DCH.Columns.Tree
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Commit deletion at the search slot. Save the caller's path head,
free the matched node, concatenate its children, and restore the path.
A missing key returns an empty subtree and its original color marker. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open scoped Classical

theorem mem_names (i : ℕ) (t : Tree) : i∈names t ↔ ∃ v ∈ t.toList, i=v.addr := by
  induction t with
  | nil => simp [names]
  | node c l v r il ir =>
    simp only [names,Finset.mem_insert,Finset.mem_union,il,ir,toList_node,List.mem_append,List.mem_cons]
    grind

theorem names_append (l r : Tree) : names (l.append r)=names l∪names r := by
  ext i
  simp only [Finset.mem_union,mem_names,Columns.Tree.mem_append_tree]
  grind

def withoutRoot : Tree → Tree
  | .nil => .nil
  | .node _ l _ r => l.append r

theorem names_withoutRoot (t : Tree) : names (withoutRoot t)⊆names t := by
  cases t <;> simp [withoutRoot,names,names_append]

def freeSlot : Routine 16 4 := ⟨2,0,fun i => if i=0 then .release 3 1 else .halt⟩

private theorem freeSlot_runs (s : Mem) (a : ℕ) (ptr : s.reg 3=.ptr a) (live : a∈s.heap) :
    freeSlot.Runs s {s with heap:=s.heap.erase a} 1 s.size := by
  let z : Mem := {s with heap:=s.heap.erase a}
  have drop : freeSlot.machine.step (freeSlot.state freeSlot.first s)=some (freeSlot.state (1 : Fin 2) z) := by
    simp [freeSlot,Routine.machine,Routine.state,PointerMachine.step,z,ptr,live]
  have shrink : z.size≤s.size := by
    change (s.heap.erase a).keys.card≤s.heap.keys.card
    rw [Finmap.keys_erase];exact Finset.card_erase_le
  exact ⟨(1 : Fin 2),rfl,(FingerTree.Code.Flow.Trace.step drop (.refl _)).weaken le_rfl (max_le le_rfl shrink)⟩

def readChildren : Code := ops [.read 0 0 13,.assignment (.copy 0 3),.read 3 2 0,.read 3 3 8]
def dropRoot : Routine 16 4 := .seq 0 (readChildren.code 0) (.seq 0 freeSlot (.seq 0 splice ((assign (.copy 14 4)).code 0)))
def cutSlot : Routine 16 4 := .seq 0 ((assign (.copy 4 14)).code 0)
  (.branch (.equal 0 15) ((set 13 1 : Code).code 0) dropRoot)

theorem cutSlot_runs (s : Mem) (t : Tree) (fs : List Crumb) (zip : Zipper s t fs) (zero : s.reg 15=.nil) :
    ∃ u,cutSlot.Runs s u ((2*spliceRate+20)*(t.depth+1)) s.size ∧
      Zipper u (withoutRoot t) fs ∧ u.reg 13=colorWord t.isBlack ∧ u.reg 15=.nil ∧
      Outside s.heap u.heap (names t) := by
  let m := s.put 14 (s.reg 4)
  have save := ((assign (.copy 4 14) : Code).sound 0 (show _=some m from rfl)).1
  cases t with
  | nil =>
    let u := m.put 13 (.scalar 1)
    have test : (Comparison.equal 0 15).target m=some true := by simp [Comparison.target,m,Store.put,zip.ptr,root,zero]
    have mark_ := ((set 13 1 : Code).sound 0 (show _=some u from rfl)).1
    have run := Routine.seq_runs 0 save (Routine.branch_runs (Q:=dropRoot) test mark_)
    exact ⟨u,run.mono (by change 4≤(2*spliceRate+20)*(0+1);omega) (by change max s.size (max s.size s.size)≤s.size;simp),
      ⟨zip.ptr,.nil,trivial,zip.stack,zip.disjoint⟩,rfl,zero,fun _ _ => rfl⟩
  | node c l v r =>
    obtain ⟨rd,hl,hr⟩ := stored_node (dir:=false) |>.mp zip.stored
    change s.heap.lookup v.addr=some (record c l v r) at rd
    obtain ⟨vl,vr,dis,ls,rs⟩ := zip.separate
    let b := (((m.put 13 (colorWord c)).put 3 (.ptr v.addr)).put 0 (root l)).put 8 (root r)
    have ptr : s.reg 0=.ptr v.addr := zip.ptr
    have test : (Comparison.equal 0 15).target m=some false := by simp [Comparison.target,m,Store.put,ptr,zero]
    have reads : readChildren.exec m=some b := by
      simp [readChildren,ops,Script.exec,Atom.exec,Assignment.eval,b,m,Store.put,ptr,rd,record,
        IntervalTree.BTree.Addressed.DirectoryMachine.row]
    let z : Mem := {b with heap:=s.heap.erase v.addr}
    have drop := freeSlot_runs b v.addr rfl (Finmap.mem_of_lookup_eq_some rd)
    have noChange (i) (neq : i≠v.addr) : z.heap.lookup i=s.heap.lookup i := Finmap.lookup_erase_ne neq
    obtain ⟨w,run,rt,tree,sep,fr,bit,head,null⟩ := splice_runs z l r
      (hl.mono (fun i hi => noChange i (fun e => vl (e ▸ hi))))
      (hr.mono (fun i hi => noChange i (fun e => vr (e ▸ hi)))) ls rs dis rfl rfl
    let u := w.put 4 (w.reg 14)
    have restored := ((assign (.copy 14 4) : Code).sound 0 (show _=some u from rfl)).1
    have frame : Outside s.heap u.heap (names (.node c l v r)) := by
      intro i hi
      simp only [names,Finset.mem_insert,not_or] at hi
      exact (fr i hi.2).trans (noChange i hi.1)
    have sub := names_withoutRoot (.node c l v r)
    have st : u.reg 4=s.reg 4 := head
    refine ⟨u,?_,⟨rt,tree,sep,?_,zip.disjoint.mono_left sub⟩,bit,null,frame⟩
    · have all_ := Routine.seq_runs 0 save (Routine.branch_runs (P:=((set 13 1 : Code).code 0)) test
        (Routine.seq_runs 0 (readChildren.sound 0 reads).1 (Routine.seq_runs 0 drop (Routine.seq_runs 0 run restored))))
      apply all_.mono
      · dsimp only [Script.cost,readChildren,ops,assign]
        have cap := Nat.mul_le_mul_left spliceRate (show l.depth+r.depth+1≤2*((.node c l v r : Tree).depth+1) by simp [depth];omega)
        nlinarith
      · have sz : z.size≤s.size := drop.output_size
        have sz' : w.size≤z.size := run.output_size
        change max s.size (max s.size (max s.size (max s.size (max z.size w.size))))≤s.size
        omega
    · rw [st];exact zip.stack.mono (fun i hi => frame i (fun a => Finset.disjoint_left.mp zip.disjoint a hi))

end DCH.Columns.TreeMachine

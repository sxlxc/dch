module

public import DCH.Columns.TreeBalance
import Mathlib.Tactic

/-! Pointer reversal for red-black edits. The incoming link of a suspended
ancestor holds the previous ancestor. Its sibling and stable data word
remain available. Returning through a black ancestor rebalances at once. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open IntervalTree.BTree.Addressed.DirectoryMachine (row)
open scoped Classical

structure Crumb where
  dir : Bool
  color : RBColor
  parent : Entry
  sibling : Tree

def Crumb.join (f : Crumb) (t : Tree) := node f.dir f.color t f.parent f.sibling

def Crumb.repair (f : Crumb) (t : Tree) :=
  match f.color with
  | red => f.join t
  | black => balanced f.dir t f.parent f.sibling

def tag : Bool → RBColor → ℕ
  | false,red => 0 | false,black => 1 | true,red => 2 | true,black => 3

def Crumb.record (f : Crumb) (tail : Word) :=
  row (.scalar (tag f.dir f.color)) f.parent.data tail (root f.sibling)

def Crumb.names (f : Crumb) := insert f.parent.addr (TreeMachine.names f.sibling)

@[simp] theorem Crumb.names_join (f : Crumb) (t : Tree) : TreeMachine.names (f.join t)=f.names∪TreeMachine.names t := by
  ext i; simp [Crumb.join,Crumb.names]; tauto

def suspend (dir : Bool) : Code :=
  .seq (ops [.read 0 (side dir) 1,.read 0 (side (!dir)) 2,.read 0 0 3,.assignment (.clear 9)])
    (.seq (.branch (.equal 3 9) (set 3 (tag dir black)) (set 3 (tag dir red)))
      (ops [.write 0 0 3,.write 0 2 4,.write 0 3 2,.assignment (.copy 0 4),.assignment (.copy 1 0)]))

private theorem suspend_row (f : Crumb) (t : Tree) (next : Word) :
    Function.update (Function.update (Function.update (orientedRow f.dir f.color t f.parent f.sibling)
      0 (.scalar (tag f.dir f.color))) 2 next) 3 (root f.sibling) = f.record next := by
  obtain ⟨d,c,v,r⟩ := f
  cases d <;> funext j <;> fin_cases j <;> rfl

theorem suspend_exec (s : Mem) (f : Crumb) (t : Tree) (tail : Word)
    (read : s.heap.lookup f.parent.addr=some (orientedRow f.dir f.color t f.parent f.sibling))
    (ptr : s.reg 0=.ptr f.parent.addr) (stk : s.reg 4=tail) :
    ∃ u, (suspend f.dir).exec s=some u ∧ u.reg 0=root t ∧ u.reg 4=.ptr f.parent.addr ∧
      u.heap=s.heap.insert f.parent.addr (f.record tail) ∧
      ∀ j : Fin 16, 5≤j.val → j≠9 → u.reg j=s.reg j := by
  let first := (((s.put 1 (root t)).put 2 (root f.sibling)).put 3 (colorWord f.color)).put 9 .nil
  let second := first.put 3 (.scalar (tag f.dir f.color))
  let u : Mem := ⟨Function.update (Function.update second.reg 4 (.ptr f.parent.addr)) 0 (root t),
    s.heap.insert f.parent.addr (f.record tail)⟩
  have e₁ : (ops [.read 0 (side f.dir) 1,.read 0 (side (!f.dir)) 2,.read 0 0 3,.assignment (.clear 9)] : Code).exec s=some first := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,Store.put,first,ptr,read]
  have e₂ : (Script.branch (.equal 3 9) (set 3 (tag f.dir black)) (set 3 (tag f.dir red)) : Code).exec first=some second := by
    cases eq : f.color <;> simp [Script.exec,Comparison.target,Merger.Physical.BridgeCode.set,assign,Atom.exec,
      Assignment.eval,first,second,Store.put,eq,colorWord]
  refine ⟨u,?_,rfl,rfl,rfl,?_⟩
  · rw [suspend,Script.exec,e₁,Option.bind_some,Script.exec,e₂,Option.bind_some]
    simp [ops,Script.exec,Atom.exec,Assignment.eval,second,first,Store.put,u,ptr,stk,read,suspend_row]
  · intro j hj n9
    have ne (k : Fin 16) (hk : k.val<5) : j≠k := fun eq => by subst k;omega
    simp [u,second,first,Store.put,n9,Function.update_of_ne (ne 0 (by decide)),Function.update_of_ne (ne 1 (by decide)),
      Function.update_of_ne (ne 2 (by decide)),Function.update_of_ne (ne 3 (by decide)),Function.update_of_ne (ne 4 (by decide))]

def restore (dir : Bool) (c : RBColor) : Code :=
  ops [.read 4 2 1,.read 4 3 2,
    .assignment (match c with | red => .constant 1 3 | black => .clear 3),
    .write 4 0 3,.write 4 (side dir) 0,.write 4 (side (!dir)) 2,
    .assignment (.copy 4 0),.assignment (.copy 1 4)]

private theorem restore_row (f : Crumb) (t : Tree) (tail : Word) :
    Function.update (Function.update (Function.update (f.record tail) 0 (colorWord f.color))
      (side f.dir) (root t)) (side (!f.dir)) (root f.sibling)=orientedRow f.dir f.color t f.parent f.sibling := by
  obtain ⟨d,c,v,r⟩ := f
  cases d <;> funext j <;> fin_cases j <;> rfl

theorem restore_exec (s : Mem) (f : Crumb) (t : Tree) (tail : Word)
    (read : s.heap.lookup f.parent.addr=some (f.record tail)) (ptr : s.reg 0=root t) (stk : s.reg 4=.ptr f.parent.addr) :
    ∃ u, (restore f.dir f.color).exec s=some u ∧ u.reg 0=root (f.join t) ∧ u.reg 4=tail ∧
      u.heap=s.heap.insert f.parent.addr (orientedRow f.dir f.color t f.parent f.sibling) ∧
      ∀ j : Fin 16, 5≤j.val → u.reg j=s.reg j := by
  let regs := Function.update (Function.update (Function.update (Function.update (Function.update
    s.reg 1 tail) 2 (root f.sibling)) 3 (colorWord f.color)) 0 (.ptr f.parent.addr)) 4 tail
  let u : Mem := ⟨regs,s.heap.insert f.parent.addr (orientedRow f.dir f.color t f.parent f.sibling)⟩
  refine ⟨u,?_,root_node.symm,rfl,rfl,?_⟩
  · have rd₂ : f.record tail 2=tail := rfl
    have rd₃ : f.record tail 3=root f.sibling := rfl
    have fixed := restore_row f t tail
    cases eq : f.color <;> simp only [eq,colorWord] at fixed <;>
      simp [restore,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,read,ptr,stk,rd₂,rd₃,fixed,u,regs,colorWord,eq]
  · intro j hj
    have ne (k : Fin 16) (hk : k.val<5) : j≠k := fun eq => by subst k;omega
    simp [u,regs,Function.update_of_ne (ne 0 (by decide)),Function.update_of_ne (ne 1 (by decide)),
      Function.update_of_ne (ne 2 (by decide)),Function.update_of_ne (ne 3 (by decide)),Function.update_of_ne (ne 4 (by decide))]

def ascent (dir : Bool) (c : RBColor) : Code :=
  .seq (restore dir c) (match c with | red => .skip | black => rebalance dir)

private theorem repair_rewrite (f : Crumb) (t : Tree) :
    Rewrite (match f.color with | red => .skip | black => rebalance f.dir) 4 (f.join t) (f.repair t) := by
  obtain ⟨dir,c,v,b⟩ := f
  cases c with
  | red => exact Rewrite.skip _ _
  | black => exact rebalance_rewrite dir t v b

theorem Crumb.repair_keys (f : Crumb) (t : Tree) : TreeMachine.names (f.repair t)=TreeMachine.names (f.join t) := (repair_rewrite f t).keys

theorem Crumb.repair_separate (f : Crumb) (t : Tree) : Separate (f.join t) → Separate (f.repair t) :=
  (repair_rewrite f t).separate

theorem ascent_exec (s : Mem) (f : Crumb) (t : Tree) (tail : Word)
    (read : s.heap.lookup f.parent.addr=some (f.record tail)) (ptr : s.reg 0=root t) (stk : s.reg 4=.ptr f.parent.addr)
    (sub : Stored s.heap t) (sib : Stored s.heap f.sibling) (sep : Separate (f.join t)) :
    ∃ u, (ascent f.dir f.color).exec s=some u ∧ u.reg 0=root (f.repair t) ∧ u.reg 4=tail ∧
      Stored u.heap (f.repair t) ∧ (∀ i ∉ names (f.join t), u.heap.lookup i=s.heap.lookup i) ∧
      ∀ j : Fin 16, 5≤j.val → u.reg j=s.reg j := by
  obtain ⟨z,ev,root,head,heap,regs⟩ := restore_exec s f t tail read ptr stk
  have ne (i) (hi : i≠f.parent.addr) : z.heap.lookup i=s.heap.lookup i := heap ▸ Finmap.lookup_insert_of_ne _ hi
  obtain ⟨va,vb,_,_,_⟩ := separate_node.mp sep
  have restored : Stored z.heap (f.join t) := stored_node.mpr ⟨heap ▸ Finmap.lookup_insert _,
    sub.mono (fun i hi => ne i (fun eq => va (eq ▸ hi))),sib.mono (fun i hi => ne i (fun eq => vb (eq ▸ hi)))⟩
  obtain ⟨u,ex,root',rep,keep,frame⟩ := (repair_rewrite f t).exec z restored sep root
  refine ⟨u,by simp only [ascent,Script.exec,ev,Option.bind_some,ex],root',(keep 4 (by decide)).trans head,
    rep,fun i hi => (frame _ hi).trans (ne _ ?_),fun j hj => (keep _ (by omega)).trans (regs _ hj)⟩
  exact fun eq => hi (eq ▸ by simp [Crumb.join])

def pop : Code :=
  let branchOn (n : ℕ) (yes no : Code) := Script.seq (set 2 n) (.branch (.equal 1 2) yes no)
  .seq (load 4 0 1) (branchOn 0 (ascent false red) (branchOn 1 (ascent false black)
    (branchOn 2 (ascent true red) (ascent true black))))

theorem pop_exec (s : Mem) (f : Crumb) (t : Tree) (tail : Word)
    (read : s.heap.lookup f.parent.addr=some (f.record tail)) (ptr : s.reg 0=root t) (stk : s.reg 4=.ptr f.parent.addr)
    (sub : Stored s.heap t) (sib : Stored s.heap f.sibling) (sep : Separate (f.join t)) :
    ∃ u, pop.exec s=some u ∧ u.reg 0=root (f.repair t) ∧ u.reg 4=tail ∧
      Stored u.heap (f.repair t) ∧ (∀ i ∉ names (f.join t), u.heap.lookup i=s.heap.lookup i) ∧
      ∀ j : Fin 16, 5≤j.val → u.reg j=s.reg j := by
  let test := min 2 (tag f.dir f.color)
  let z := (s.put 1 (.scalar (tag f.dir f.color))).put 2 (.scalar test)
  obtain ⟨u,ev,rt,st,rep,pres,keep⟩ := ascent_exec z f t tail read ptr stk sub sib sep
  refine ⟨u,?_,rt,st,rep,pres,fun j hj => (keep _ hj).trans ?_⟩
  · have rd : f.record tail 0=.scalar (tag f.dir f.color) := rfl
    obtain ⟨dir,c,v,b⟩ := f
    cases dir <;> cases c <;> simp only [z,test,tag] at ev <;>
      simpa [pop,load,Merger.Physical.BridgeCode.set,assign,Script.exec,Atom.exec,Assignment.eval,
        Comparison.target,stk,read,rd,tag,Store.put,z,test] using ev
  · have h1 : j≠1 := by intro e;subst j;contradiction
    have h2 : j≠2 := by intro e;subst j;contradiction
    simp [z,Store.put,h1,h2]

end DCH.Columns.TreeMachine

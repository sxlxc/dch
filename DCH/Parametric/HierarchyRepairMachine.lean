module

public import DCH.Parametric.HierarchySeekMachine
public import DCH.Parametric.PageRootMachine
import Mathlib.Tactic

/-! Apply a changed child to the innermost saved hierarchy frame.
The frame supplies the edited resident, physical arity, surviving
sibling descriptors and outer continuation. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchyRepairMachine
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Frames)
open PageCollectMachine (Indexed)
open PageOverflowMachine (Packed)
open HierarchySeekMachine (Handles Frame Stack frameRow)
open scoped Classical

abbrev Mem := PointerMachine.Store 36 4
abbrev Code := Script 36 4

def loadFrame : Code := ops [.read 32 1 27,.read 32 2 16,.assignment (.copy 0 24),
  .assignment (.copy 33 26),.assignment (.clear 5)]
def popFrame : Code := ops [.read 32 0 20,.read 32 3 32]
def branches : Routine 36 4 := .branch (.equal 1 5) (PageInsertMachine.same.bank 4) (PageRepairMachine.two.bank 6)
def program : Routine 36 4 := .seq 0 (loadFrame.code 0) (.seq 0 branches (popFrame.code 0))

def Inputs {α : Type} (addr : α→ℕ) (s : Mem) : Growth (RecordKeys.Item α) → Prop
  | .one a => s.reg 0=.ptr (addr a.data) ∧ s.reg 1=.nil ∧ Indexed addr s.heap (.tip a)
  | .two a b => s.reg 0=.ptr (addr a.data) ∧ s.reg 1=.ptr (addr b.data) ∧
      Indexed addr s.heap (.tip a) ∧ Indexed addr s.heap (.tip b)

def entries {α : Type} (f : RecordKeys.Page.Focus α) : Growth (RecordKeys.Item α) → ℕ
  | .one _ => 0
  | .two a b => (PageOverflowMachine.editedItems f a b).length

private theorem branch_runs {α : Type} (addr : α→ℕ) (s : Mem) (g : ℕ) (st : RecordKeys.Store α)
    (f : RecordKeys.Page.Focus α) (z : Growth (RecordKeys.Item α)) {w}
    (input : Inputs addr s z) (copy : s.reg 24=s.reg 0) (nil_ : s.reg 5=.nil)
    (frames : Frames addr s.heap w f.path) (cursor : s.reg 16=w)
    (siblings : ∀ k∈f.path, Indexed addr s.heap (PageEditMachine.sibling k))
    (degree : s.reg 26=.scalar (g:ℝ)) (arity : s.reg 27=.scalar (st.arity:ℝ)) :
    let n := entries f z
    ∃ u, branches.Runs s u (120*f.path.length+776*n+232) (s.size+2*f.path.length+18*n+3) ∧
      Packed addr (u.base (K:=6)) (st.repair g f z).ret ∧ Kept s.heap u.heap ∧
      u.size≤s.size+2*f.path.length+18*n+3 ∧ (∀ i : Fin 4,u.reg (Fin.natAdd 32 i)=s.reg (Fin.natAdd 32 i)) := by
  cases z with
  | one a =>
    obtain ⟨arg,right,idx⟩ := input
    have go : (Comparison.equal 1 5).target s=some true := by simp [Comparison.target,right,nil_]
    obtain ⟨m,tr,out,keep,size⟩ := PageInsertMachine.replace_runs addr (s.base (K:=4)) g st f a idx (copy.trans arg) frames cursor
    let u := m.extend (s.extra (R:=32) (K:=4))
    have run := PageInsertMachine.same.bank_runs (s.extra (R:=32) (K:=4)) tr
    rw [Store.extend_base] at run
    have use := Routine.branch_runs (Q:=PageRepairMachine.two.bank 6) go run
    have su : u.size=s.size+2*f.path.length := size
    exact ⟨u,use.mono (by change 120*f.path.length+12+1≤120*f.path.length+776*0+232;omega)
      (by change max s.size (s.size+2*f.path.length)≤s.size+2*f.path.length+18*0+3;omega),
      out,keep,by change u.size≤s.size+2*f.path.length+18*0+3;omega,fun i => by simp [u,Store.extend,Store.extra]⟩
  | two a b =>
    obtain ⟨arg,right,leftIdx,rightIdx⟩ := input
    have go : (Comparison.equal 1 5).target s=some false := by simp [Comparison.target,right,nil_]
    obtain ⟨m,tr,out,keep,size⟩ := PageRepairMachine.two_runs addr (s.base (K:=6)) g st f a b arg right
      leftIdx rightIdx frames cursor siblings degree arity
    let u := m.extend (s.extra (R:=30) (K:=6))
    have run := PageRepairMachine.two.bank_runs (s.extra (R:=30) (K:=6)) tr
    rw [Store.extend_base] at run
    have use := Routine.branch_runs (P:=PageInsertMachine.same.bank 4) go run
    let n := entries f (.two a b)
    exact ⟨u,use.mono (by change 120*f.path.length+776*n+230+1≤120*f.path.length+776*n+232;omega)
      (by change max s.size (s.size+2*f.path.length+18*n+3)≤s.size+2*f.path.length+18*n+3;omega),
      out,keep,size,fun i => by fin_cases i <;> rfl⟩

/-- Pop one actual search frame, repair its page and return its stable
resident pointer on port 20 and its outer continuation on port 32. -/
theorem repair_runs (addr : Handles) (s : Mem) (g : ℕ) (p : HierarchySeekMachine.Frame)
    (z : Growth (RecordKeys.Item (RecordKeys.Tree p.height))) {i fs}
    (input : Inputs (addr p.height) s z) (frame : Stack addr s.heap (.ptr i) (p::fs))
    (head : s.reg 32=.ptr i) (degree : s.reg 33=.scalar (g:ℝ))
    (siblings : ∀ k∈p.focus.path, Indexed (addr p.height) s.heap (PageEditMachine.sibling k)) :
    let f := p.focus
    let n := entries f z
    ∃ u w, program.Runs s u (120*f.path.length+776*n+250) (s.size+2*f.path.length+18*n+3) ∧
      Packed (addr p.height) (u.base (K:=6)) (p.tree.2.repair g f z).ret ∧
      u.reg 20=.ptr (addr (p.height+1) p.tree) ∧ u.reg 32=w ∧ Stack addr u.heap w fs ∧
      Kept s.heap u.heap ∧ u.size≤s.size+2*f.path.length+18*n+3 ∧
      u.reg 33=s.reg 33 ∧ u.reg 34=s.reg 34 ∧ u.reg 35=s.reg 35 := by
  cases frame with | @cons _ _ _ y w rd zip tail =>
    let a := ((((s.put 27 (.scalar (p.tree.2.arity:ℝ))).put 16 y).put 24 (s.reg 0)).put 26 (s.reg 33)).put 5 .nil
    have first : loadFrame.exec s=some a := by
      simp [loadFrame,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,a,head,rd,frameRow,row]
    have unchanged : Inputs (addr p.height) a z := by cases z <;> exact input
    obtain ⟨m,tr,packed,keep,space,high⟩ := branch_runs (addr p.height) a g p.tree.2 p.focus z unchanged rfl rfl
      zip rfl siblings degree rfl
    have again : m.reg 32=.ptr i := (high 0).trans head
    let u := (m.put 20 (.ptr (addr (p.height+1) p.tree))).put 32 w
    have done_ : popFrame.exec m=some u := by
      simp [popFrame,ops,Script.exec,Atom.exec,Store.put,Function.update,u,again,keep _ _ rd,frameRow,row]
    have r := Routine.seq_runs 0 (loadFrame.sound 0 first).1 (Routine.seq_runs 0 tr (popFrame.sound 0 done_).1)
    let d := p.focus.path.length
    let n := entries p.focus z
    have ms : m.size≤s.size+2*d+18*n+3 := space
    refine ⟨u,w,r.mono ?_ ?_,?_,rfl,rfl,tail.mono keep,keep,ms,high 1,high 2,high 3⟩
    · change 10+1+(120*d+776*n+232+1+4)≤120*d+776*n+250;omega
    · change max s.size (max (s.size+2*d+18*n+3) m.size)≤s.size+2*d+18*n+3;omega
    · cases result : (p.tree.2.repair g p.focus z).ret <;> rw [result] at packed <;> exact packed

def rootArgs : Code := ops [.assignment (.copy 34 30),.assignment (.copy 35 31)]
def root : Routine 36 4 := .seq 0 program (.seq 0 (rootArgs.code 0) (PageRootMachine.grow.bank 4))

/-- Commit the changed child carried to the last ancestor of any
height. Overflow allocates a sibling and a new root in the actual heap. -/
theorem root_runs (addr : Handles) (s : Mem) (g : ℕ) (p : HierarchySeekMachine.Frame)
    (z : Growth (RecordKeys.Item (RecordKeys.Tree p.height))) {i vertical contact}
    (input : Inputs (addr p.height) s z) (frame : Stack addr s.heap (.ptr i) [p])
    (head : s.reg 32=.ptr i) (degree : s.reg 33=.scalar (g:ℝ))
    (siblings : ∀ k∈p.focus.path, Indexed (addr p.height) s.heap (PageEditMachine.sibling k))
    (slot : PageRootMachine.Slot s.heap (addr (p.height+1) p.tree))
    (vp : s.reg 34=.ptr vertical) (cp : s.reg 35=.ptr contact) :
    let f := p.focus
    let n := entries f z
    let result := (p.tree.2.repair g f z).ret
    let old := addr (p.height+1) p.tree
    ∃ u sib grand, root.Runs s u (120*f.path.length+776*n+544) (s.size+2*f.path.length+18*n+13) ∧
      u.reg 0=.ptr (PageRootMachine.rootId old grand result) ∧
      PageRootMachine.Published (addr p.height) u.heap old sib grand result ∧
      (∀ a b,result=.two a b → sib∉s.heap.keys ∧ grand∉s.heap.keys ∧ sib≠grand) := by
  obtain ⟨m,w,repair,packed,parent,_,_,keep,space,_,mv,mc⟩ := repair_runs addr s g p z input frame head degree siblings
  let a := (m.put 30 (.ptr vertical)).put 31 (.ptr contact)
  have args : rootArgs.exec m=some a := by simp [rootArgs,ops,Script.exec,Atom.exec,Assignment.eval,
    Store.put,Function.update,a,mv.trans vp,mc.trans cp]
  let old := addr (p.height+1) p.tree
  let result := (p.tree.2.repair g p.focus z).ret
  have px : Packed (addr p.height) ((a.base (K:=4)).base (K:=2)) result := by
    change Packed (addr p.height) (m.base (K:=6)) result at packed
    cases eq : result <;> rw [eq] at packed <;> exact packed
  obtain ⟨b,sib,grand,tr,out,pages,_,fresh⟩ := PageRootMachine.grow_runs (addr p.height) (a.base (K:=4)) old
    result px (slot.mono keep) parent rfl rfl
  let u := b.extend (a.extra (K:=4) (R:=32))
  have publish := PageRootMachine.grow.bank_runs (a.extra (K:=4) (R:=32)) tr
  rw [Store.extend_base] at publish
  have all_ := Routine.seq_runs 0 repair (Routine.seq_runs 0 (rootArgs.sound 0 args).1 publish)
  let d := p.focus.path.length
  let n := entries p.focus z
  have ms : m.size≤s.size+2*d+18*n+3 := space
  have live {j} (hj : j∈s.heap.keys) : j∈a.heap.keys := by
    cases hit : s.heap.lookup j with
    | none => exact False.elim (Finmap.lookup_eq_none.mp hit (Finmap.mem_keys.mp hj))
    | some r => exact Finmap.mem_of_lookup_eq_some (keep _ _ hit)
  refine ⟨u,sib,grand,all_.mono ?_ ?_,out,pages,?_⟩
  · change 120*d+776*n+250+1+(4+1+288)≤120*d+776*n+544;omega
  · change max (s.size+2*d+18*n+3) (max m.size (m.size+10))≤s.size+2*d+18*n+13;omega
  · intro l r split
    obtain ⟨left,right,ne⟩ := fresh l r split
    exact ⟨fun h => left (live h),fun h => right (live h),ne⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchyRepairMachine

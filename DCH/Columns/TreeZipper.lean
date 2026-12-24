module

public import DCH.Columns.TreeSpliceFrame
import Mathlib.Tactic

/-! Framed zipper actions for physical deletion. The sum of the ordinary
subtree and its suspended ancestors owns a fixed set of live records.
All other heap records may be used by the caller or a second tree. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

structure Zipper (s : Mem) (t : Tree) (fs : List Crumb) : Prop where
  ptr : s.reg 0=root t
  stored : Stored s.heap t
  separate : Separate t
  stack : Stack s.heap (s.reg 4) fs
  disjoint : Disjoint (names t) (stackNames fs)

def Outside (h k : Heap 4) (region : Finset ℕ) := ∀ i ∉ region,k.lookup i=h.lookup i
def Held (s u : Mem) := ∀ j : Fin 16, 5≤j.val → j≠9 → u.reg j=s.reg j

theorem Held.trans {s u v : Mem} (old : Held s u) (newer : Held u v) : Held s v :=
  fun j h n => (newer j h n).trans (old j h n)

theorem Outside.compose {h k m : Heap 4} {a b c : Finset ℕ} (old : Outside h k a) (newer : Outside k m b)
    (sa : a⊆c) (sb : b⊆c) : Outside h m c :=
  fun i hi => (newer i (fun z => hi (sb z))).trans (old i (fun z => hi (sa z)))

theorem Zipper.link {s : Mem} {t f fs} (zip : Zipper s t (f::fs)) :
    ∃ u, (restore f.dir f.color).exec s=some u ∧ Zipper u (f.join t) fs ∧
      Outside s.heap u.heap f.names ∧ Held s u := by
  obtain ⟨ptr,sub,st,frames,dis⟩ := zip
  generalize head : s.reg 4=w at frames
  cases frames with
  | @cons _ tail _ rd sib sep parent safe rest =>
    have split := Finset.disjoint_union_right.mp dis
    have clean : Separate (f.join t) := separate_node.mpr
      ⟨fun h => Finset.disjoint_left.mp split.1 h (by simp [Crumb.names]),parent,
       split.1.mono_right (by intro i hi;simp [Crumb.names,hi]),st,sep⟩
    obtain ⟨u,ev,rt,sts,tree,frame,save⟩ := link_exec s f t tail rd ptr head sub sib clean
    refine ⟨u,ev,⟨rt,tree,clean,?_,?_⟩,frame,fun j hi _ => save j hi⟩
    · rw [sts];exact rest.mono (fun i hi => frame i (fun hit => Finset.disjoint_left.mp safe hit hi))
    · rw [f.names_join,Finset.disjoint_union_left];exact ⟨safe,split.2⟩

def savingHead (P : Code) : Code := .seq (assign (.copy 4 9)) (.seq P (assign (.copy 9 4)))

theorem Zipper.rewrite {s : Mem} {t v fs P} (zip : Zipper s t fs) (rewrite : Rewrite P 5 t v) :
    ∃ u, (savingHead P).exec s=some u ∧ Zipper u v fs ∧ Outside s.heap u.heap (names t) ∧ Held s u := by
  let z := s.put 9 (s.reg 4)
  obtain ⟨b,ev,rt,tree,regs,frame⟩ := rewrite.exec z zip.stored zip.separate zip.ptr
  have saved : b.reg 9=s.reg 4 := (regs 9 (by decide)).trans (by simp [z,Store.put])
  let u := b.put 4 (b.reg 9)
  refine ⟨u,by simp [savingHead,assign,Script.exec,Atom.exec,Assignment.eval,z,u,ev],?_,frame,?_⟩
  · refine ⟨rt,tree,rewrite.separate zip.separate,?_,rewrite.keys ▸ zip.disjoint⟩
    have st : u.reg 4=s.reg 4 := (show u.reg 4=b.reg 9 by simp [u,Store.put]).trans saved
    rw [st]
    exact zip.stack.mono (fun i hi => frame i (fun h => Finset.disjoint_left.mp zip.disjoint h hi))
  · intro j hi n9
    have n4 : j≠4 := by intro e;subst j;contradiction
    exact (Function.update_of_ne n4 ..).trans ((regs j hi).trans (Function.update_of_ne n9 ..))

/-- Descend a child after choosing the marker stored in its parent.
The marker can encode the result of testing the original child's color. -/
theorem Zipper.push {s : Mem} {fs} (dir : Bool) (c marker : RBColor) (t : Tree) (v : Entry) (b : Tree)
    (zip : Zipper s (node dir c t v b) fs) :
    let f : Crumb := ⟨dir,marker,v,b⟩
    ∃ u, (suspendAs dir marker).exec s=some u ∧ Zipper u t (f::fs) ∧
      Outside s.heap u.heap {v.addr} ∧ Held s u := by
  obtain ⟨r,old,sep,frames,out⟩ := zip
  obtain ⟨rd,sub,sib⟩ := stored_node.mp old
  obtain ⟨vt,vb,tb,st,sb⟩ := separate_node.mp sep
  obtain ⟨u,ev,rt,head,heap,save⟩ := suspendAs_exec s ⟨dir,c,v,b⟩ t (s.reg 4) marker rd (r.trans root_node) rfl
  have keep (i) (ne : i≠v.addr) : u.heap.lookup i=s.heap.lookup i := heap ▸ Finmap.lookup_insert_of_ne _ ne
  let f : Crumb := ⟨dir,marker,v,b⟩
  have keys : names (node dir c t v b)=f.names∪names t := by ext; simp [f,Crumb.names];tauto
  have split := Finset.disjoint_union_left.mp (keys ▸ out)
  refine ⟨u,ev,⟨rt,sub.mono (fun i hi => keep i (fun e => vt (e ▸ hi))),st,?_,?_⟩,
    fun i hi => keep _ (by simpa using hi),save⟩
  · rw [head]
    refine Stack.cons (heap ▸ Finmap.lookup_insert _) (sib.mono (fun i hi => keep i (fun e => vb (e ▸ hi)))) sb vb split.1
      (frames.mono (fun i hi => keep i (fun e => Finset.disjoint_left.mp split.1 (show i∈f.names by simp [e,f,Crumb.names]) hi)))
  · rw [stackNames,Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_insert.mp hj).elim (fun e => vt (e ▸ hi))
      (Finset.disjoint_left.mp tb hi)),split.2⟩

def region (f : JoinFrame) (t : Tree) := stackNames f.crumbs∪names t

theorem JoinFrame.apply_names (f : JoinFrame) (t : Tree) : names (f.apply t)=region f t := by
  cases f with
  | one dir v b => ext;simp [JoinFrame.apply,region,crumbs,stackNames,Crumb.names];tauto
  | pair c a x y d =>
    have ok := (finishPair_ok c a x y d t).keys
    rw [JoinFrame.apply,ok]
    ext;simp [region,crumbs,stackNames,Crumb.names,names];tauto

def pairStep (c : RBColor) : Code := .seq (restore false black) (.seq (savingHead (paint c))
  (.seq (restore true c) (savingHead (finishPair c))))

theorem pairStep_exec (s : Mem) (c : RBColor) (a : Tree) (x y : Entry) (d t : Tree) (fs : List Crumb)
    (zip : Zipper s t ((JoinFrame.pair c a x y d).crumbs++fs)) :
    let f := JoinFrame.pair c a x y d
    ∃ u, (pairStep c).exec s=some u ∧ Zipper u (f.apply t) fs ∧ Outside s.heap u.heap (region f t) ∧ Held s u := by
  let outer : Crumb := ⟨true,c,x,a⟩
  let inner : Crumb := ⟨false,black,y,d⟩
  obtain ⟨m,r₁,one,f₁,k₁⟩ := (show Zipper s t (inner::outer::fs) from zip).link
  obtain ⟨b,r₂,two,f₂,k₂⟩ := one.rewrite ((paint_rewrite c _).weaken (by decide : 3≤5))
  rw [show painted c (inner.join t)=RBNode.node c t y d from rfl] at two
  obtain ⟨l,r₃,three,f₃,k₃⟩ := two.link
  obtain ⟨u,r₄,done_,f₄,k₄⟩ := three.rewrite (finishPair_ok c a x y d t)
  refine ⟨u,?_,done_,?_,((k₁.trans k₂).trans k₃).trans k₄⟩
  · rw [pairStep,Script.exec,r₁,Option.bind_some,Script.exec,r₂,Option.bind_some,Script.exec,r₃,Option.bind_some,r₄]
  · intro i hi
    simp only [region,JoinFrame.crumbs,stackNames,Finset.mem_union,Finset.notMem_empty,or_false,Crumb.names,Finset.mem_insert,not_or] at hi
    have h₁ := f₁ i (by simpa [inner,Crumb.names] using hi.1.1)
    have h₂ := f₂ i (by simp [inner,Crumb.join,hi])
    have h₃ := f₃ i (by simpa [outer,Crumb.names] using hi.1.2)
    have h₄ := f₄ i (by simp [outer,Crumb.join,names,hi])
    exact h₄.trans (h₃.trans (h₂.trans h₁))

end DCH.Columns.TreeMachine

module

public import DCH.Columns.TreeMachine
import Mathlib.Tactic

/-! Local, in-place rewrites inside a red-black tree. A rewrite can be
lifted to either child without invalidating sibling or caller pointers. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open scoped Classical

structure Rewrite (P : Code) (limit : ℕ) (t v : Tree) : Prop where
  keys : names v=names t
  separate : Separate t → Separate v
  exec : ∀ s : Mem, Stored s.heap t → Separate t → s.reg 0=root t →
    ∃ u, P.exec s=some u ∧ u.reg 0=root v ∧ Stored u.heap v ∧
      (∀ j : Fin 16, limit ≤ j.val → u.reg j=s.reg j) ∧ (∀ i ∉ names t, u.heap.lookup i=s.heap.lookup i)

theorem Rewrite.weaken (e : Rewrite P m t v) (le : m ≤ n) : Rewrite P n t v :=
  ⟨e.keys,e.separate,fun s h d atRoot => by
    obtain ⟨u,ev,ptr,rep,keep,frame⟩ := e.exec s h d atRoot
    exact ⟨u,ev,ptr,rep,fun j hj => keep _ (le.trans hj),frame⟩⟩

theorem Rewrite.skip (t : Tree) (n : ℕ) : Rewrite .skip n t t :=
  ⟨rfl,id,fun s h _ atRoot => ⟨s,rfl,atRoot,h,fun _ _ => rfl,fun _ _ => rfl⟩⟩

theorem Rewrite.seq (a : Rewrite P n t v) (b : Rewrite Q n v w) : Rewrite (.seq P Q) n t w :=
  ⟨b.keys.trans a.keys,b.separate ∘ a.separate,fun s h d ptr => by
    obtain ⟨u,ev,root,rep,keep,frame⟩ := a.exec s h d ptr
    obtain ⟨z,ev',root',rep',keep',frame'⟩ := b.exec u rep (a.separate d) root
    exact ⟨z,by simp [Script.exec,ev,ev'],root',rep',fun j hj => (keep' _ hj).trans (keep _ hj),
      fun i hi => (frame' i (a.keys ▸ hi)).trans (frame i hi)⟩⟩

theorem rotation (dir : Bool) (cx cy) (a : Tree) (x : Entry) (b : Tree) (y : Entry) (d : Tree) :
    Rewrite (rotate dir) 3 (before dir cx cy a x b y d) (after dir cx cy a x b y d) := by
  refine ⟨rotate_names,rotate_separate,fun s old sep ptr => ?_⟩
  rw [before,root_node] at ptr
  obtain ⟨u,ev,rep,root_,keep,frame⟩ := rotate_exec s dir cx cy a x b y d old sep ptr
  refine ⟨u,ev,root_node.symm ▸ root_,rep,keep,fun i hi => ?_⟩
  simp only [before,names_node,Finset.mem_insert,Finset.mem_union,not_or] at hi
  exact frame i hi.2.1.1 hi.1

def whenChild (dir : Bool) (save : Fin 16) (P : Code) : Code :=
  .seq (ops [.assignment (.copy 0 save),.read 0 (side dir) 0])
    (.seq P (ops [.write save (side dir) 0,.assignment (.copy save 0)]))

theorem Rewrite.child (e : Rewrite P n a a') (dir : Bool) (save : Fin 16)
    (safe : n ≤ save.val) (nz : save ≠ 0) (c) (v : Entry) (b : Tree) :
    Rewrite (whenChild dir save P) (save.val+1) (node dir c a v b) (node dir c a' v b) := by
  refine ⟨by simp [e.keys],?_,?_⟩
  · simp only [separate_node,e.keys]
    exact fun ⟨x,y,d,l,r⟩ => ⟨x,y,d,e.separate l,r⟩
  intro s rep sep ptr
  obtain ⟨read,left,right⟩ := stored_node.mp rep
  obtain ⟨va,vb,dis,da,_⟩ := separate_node.mp sep
  rw [root_node] at ptr
  let z := (s.put save (.ptr v.addr)).put 0 (root a)
  have prep : (ops [.assignment (.copy 0 save),.read 0 (side dir) 0] : Code).exec s=some z := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,ptr,Store.put,Function.update_of_ne (Ne.symm nz),read,z]
  obtain ⟨m,ev,root',sub,kept,frame⟩ := e.exec z left da (by simp [z,Store.put])
  have saved : m.reg save=.ptr v.addr := (kept save safe).trans (by simp [z,Store.put,nz])
  have read' := (frame v.addr va).trans read
  let h := m.heap.insert v.addr (orientedRow dir c a' v b)
  let u : Mem := ⟨Function.update m.reg 0 (.ptr v.addr),h⟩
  refine ⟨u,?_,by simp [u,root_node],?_,?_,?_⟩
  · rw [whenChild,Script.exec,prep,Option.bind_some,Script.exec,ev,Option.bind_some]
    simp [ops,Script.exec,Atom.exec,Assignment.eval,saved,read',root',update_near,Store.put,u,h]
  · apply stored_node.mpr
    refine ⟨Finmap.lookup_insert _,sub.mono (fun i hi => Finmap.lookup_insert_of_ne _ ?_),
      right.mono (fun i hi => (Finmap.lookup_insert_of_ne _ ?_).trans (frame _ (fun ha => Finset.disjoint_left.mp dis ha hi)))⟩
    · exact fun eq => va (e.keys ▸ eq ▸ hi)
    · exact fun eq => vb (eq ▸ hi)
  · intro j hj
    have nj : j ≠ save := fun eq => by subst j; omega
    have z0 : j ≠ 0 := by intro eq;subst j;change save.val+1≤0 at hj;omega
    change Function.update m.reg 0 _ j=_
    rw [Function.update_of_ne z0,kept _ (by omega)]
    simp [z,Store.put,nj,z0]
  · intro i hi
    simp only [names_node,Finset.mem_insert,Finset.mem_union,not_or] at hi
    exact (Finmap.lookup_insert_of_ne _ hi.1).trans (frame _ hi.2.1)

def paint (c : RBColor) : Code :=
  .seq (assign (.clear 2)) (.branch (.equal 0 2) .skip
    (.seq (match c with | red => set 2 1 | black => assign (.clear 2)) (.atom (.write 0 0 2))))

def painted (c : RBColor) : Tree → Tree
  | .nil => .nil
  | .node _ l v r => .node c l v r

@[simp] theorem painted_node : painted c' (node dir c l v r)=node dir c' l v r := by cases dir <;> rfl

theorem paint_rewrite (c : RBColor) (t : Tree) : Rewrite (paint c) 3 t (painted c t) := by
  cases t with
  | nil =>
    refine ⟨rfl,id,fun s rep _ ptr => ?_⟩
    let u := s.put 2 .nil
    refine ⟨u,?_,ptr,rep,fun j hj => Function.update_of_ne (show j≠2 by intro e;subst j;contradiction) ..,fun _ _ => rfl⟩
    change s.reg 0=.nil at ptr
    simp [paint,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Store.put,ptr,u]
  | node d a v b =>
    refine ⟨rfl,id,fun s rep sep ptr => ?_⟩
    obtain ⟨read,ha,hb⟩ := stored_node (dir:=false) |>.mp rep
    obtain ⟨va,vb,_,_,_⟩ := separate_node (dir:=false) |>.mp sep
    let h := s.heap.insert v.addr (record c a v b)
    let u : Mem := ⟨Function.update s.reg 2 (colorWord c),h⟩
    have fix (i) (hi : i≠v.addr) : h.lookup i=s.heap.lookup i := Finmap.lookup_insert_of_ne _ hi
    refine ⟨u,?_,ptr,.node (Finmap.lookup_insert _)
      (ha.mono (fun i hi => fix i (fun e => va (e ▸ hi)))) (hb.mono (fun i hi => fix i (fun e => vb (e ▸ hi)))),
      fun j hj => Function.update_of_ne (show j≠2 by intro e;subst j;contradiction) ..,?_⟩
    · change s.reg 0=.ptr v.addr at ptr
      have recolor := update_color false d c a v b
      change Function.update (record d a v b) 0 (colorWord c)=record c a v b at recolor
      change s.heap.lookup v.addr=some (record d a v b) at read
      cases c <;> simp only [colorWord] at recolor <;>
        simp [paint,assign,Merger.Physical.BridgeCode.set,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
          Store.put,ptr,read,colorWord,u,h,recolor]
    · exact fun i hi => fix _ (fun eq => hi (eq ▸ (by simp [names])))

end DCH.Columns.TreeMachine

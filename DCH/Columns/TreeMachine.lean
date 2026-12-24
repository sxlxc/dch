module

public import DCH.Columns.Tree
public import DCH.Merger.Machine.BridgeScript
public import DCH.IntervalTree.DirectoryMachine
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Mutable red-black nodes on a shared four-field heap. Every vertex has
a stable data word and address. Rotations rewire the existing nodes, so
a finger to a vertex stays valid across a rotation. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open IntervalTree.BTree.Addressed.DirectoryMachine (row)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

structure Entry where
  addr : ℕ
  data : Word

abbrev Tree := RBNode Entry
abbrev Mem := Store 16 4
abbrev Code := Script 16 4

def root : Tree → Word
  | .nil => .nil
  | .node _ _ v _ => .ptr v.addr

def colorWord : RBColor → Word
  | red => .scalar 1
  | black => .nil

/-- A node stores its color, its data word, and its two child links. -/
def record (c : RBColor) (l : Tree) (v : Entry) (r : Tree) : Fin 4 → Word :=
  row (colorWord c) v.data (root l) (root r)

def names : Tree → Finset ℕ
  | .nil => ∅
  | .node _ l v r => insert v.addr (names l ∪ names r)

inductive Stored (h : Heap 4) : Tree → Prop
  | nil : Stored h .nil
  | node {c l v r} (read : h.lookup v.addr = some (record c l v r))
      (left : Stored h l) (right : Stored h r) : Stored h (.node c l v r)

def Separate : Tree → Prop
  | .nil => True
  | .node _ l v r => v.addr ∉ names l ∧ v.addr ∉ names r ∧ Disjoint (names l) (names r) ∧ Separate l ∧ Separate r

theorem Stored.mono {h k : Heap 4} {t} (rep : Stored h t)
    (pres : ∀ i ∈ names t, k.lookup i=h.lookup i) : Stored k t := by
  induction rep with
  | nil => exact .nil
  | @node c l v r read _ _ il ir =>
    exact .node ((pres _ (by simp [names])).trans read)
      (il (fun i hi => pres i (by simp [names,hi]))) (ir (fun i hi => pres i (by simp [names,hi])))

def side (right : Bool) : Fin 4 := if right then 3 else 2

/-- Write the tree with the near child first in either orientation. -/
def node (right : Bool) (c : RBColor) (a : Tree) (v : Entry) (b : Tree) : Tree :=
  if right then .node c b v a else .node c a v b

def orientedRow (right : Bool) (c : RBColor) (a : Tree) (v : Entry) (b : Tree) :=
  if right then record c b v a else record c a v b

@[simp] theorem root_node : root (node dir c a v b)=.ptr v.addr := by cases dir <;> rfl

@[simp] theorem names_node : names (node dir c a v b)=insert v.addr (names a ∪ names b) := by
  cases dir <;> simp [node,names,Finset.union_comm]

theorem stored_node : Stored h (node dir c a v b) ↔
    h.lookup v.addr=some (orientedRow dir c a v b) ∧ Stored h a ∧ Stored h b := by
  cases dir <;> simp only [node,orientedRow,Bool.false_eq_true,ite_false,ite_true]
  all_goals constructor
  · intro h; cases h with | node lk ha hb => exact ⟨lk,ha,hb⟩
  · rintro ⟨lk,ha,hb⟩; exact .node lk ha hb
  · intro h; cases h with | node lk hb ha => exact ⟨lk,ha,hb⟩
  · rintro ⟨lk,ha,hb⟩; exact .node lk hb ha

theorem separate_node : Separate (node dir c a v b) ↔
    v.addr ∉ names a ∧ v.addr ∉ names b ∧ Disjoint (names a) (names b) ∧ Separate a ∧ Separate b := by
  cases dir <;> simp only [node,Separate,Bool.false_eq_true,ite_false,ite_true]
  rw [disjoint_comm]; tauto

@[simp] theorem oriented_near : orientedRow dir c a v b (side dir)=root a := by cases dir <;> rfl
@[simp] theorem oriented_far : orientedRow dir c a v b (side (!dir))=root b := by cases dir <;> rfl
@[simp] theorem oriented_color : orientedRow dir c a v b 0=colorWord c := by cases dir <;> rfl
@[simp] theorem oriented_data : orientedRow dir c a v b 1=v.data := by cases dir <;> rfl

theorem update_near (dir : Bool) (c) (a a' : Tree) (v b) :
    Function.update (orientedRow dir c a v b) (side dir) (root a')=orientedRow dir c a' v b := by
  cases dir <;> funext i <;> fin_cases i <;> rfl

theorem update_far (dir : Bool) (c) (a : Tree) (v) (b b' : Tree) :
    Function.update (orientedRow dir c a v b) (side (!dir)) (root b')=orientedRow dir c a v b' := by
  cases dir <;> funext i <;> fin_cases i <;> rfl

theorem update_color (dir : Bool) (c c') (a : Tree) (v b) :
    Function.update (orientedRow dir c a v b) 0 (colorWord c')=orientedRow dir c' a v b := by
  cases dir <;> funext i <;> fin_cases i <;> rfl

/-- Promote the near child. The input and result roots use register zero.
The routine touches two link fields and allocates no records. -/
def rotate (dir : Bool) : Code := ops [
  .read 0 (side dir) 1, .read 1 (side (!dir)) 2,
  .write 0 (side dir) 2, .write 1 (side (!dir)) 0, .assignment (.copy 1 0)]

def before (dir : Bool) (cx cy : RBColor) (a : Tree) (x : Entry) (b : Tree) (y : Entry) (d : Tree) :=
  node dir cy (node dir cx a x b) y d

def after (dir : Bool) (cx cy : RBColor) (a : Tree) (x : Entry) (b : Tree) (y : Entry) (d : Tree) :=
  node dir cx a x (node dir cy b y d)

@[simp] theorem rotate_names : names (after dir cx cy a x b y d)=names (before dir cx cy a x b y d) := by
  ext i; simp [before,after]; tauto

theorem rotate_separate (h : Separate (before dir cx cy a x b y d)) :
    Separate (after dir cx cy a x b y d) := by
  simp only [before,after,separate_node,names_node,Finset.mem_insert,Finset.mem_union,
    Finset.disjoint_insert_left,Finset.disjoint_insert_right,Finset.disjoint_union_left,
    Finset.disjoint_union_right] at h ⊢
  grind

theorem rotate_exec (s : Mem) (dir : Bool) (cx cy) (a : Tree) (x : Entry) (b : Tree) (y : Entry) (d : Tree)
    (old : Stored s.heap (before dir cx cy a x b y d)) (sep : Separate (before dir cx cy a x b y d))
    (ptr : s.reg 0=.ptr y.addr) :
    ∃ u, (rotate dir).exec s=some u ∧ Stored u.heap (after dir cx cy a x b y d) ∧
      u.reg 0=.ptr x.addr ∧ (∀ j : Fin 16, 2<j.val → u.reg j=s.reg j) ∧
      (∀ i, i≠x.addr → i≠y.addr → u.heap.lookup i=s.heap.lookup i) := by
  obtain ⟨readY,sub,hd⟩ := stored_node.mp old
  obtain ⟨readX,ha,hb⟩ := stored_node.mp sub
  obtain ⟨yab,yd,dist,subSep,_⟩ := separate_node.mp sep
  obtain ⟨xa,xb,_,_,_⟩ := separate_node.mp subSep
  simp only [names_node,Finset.mem_insert,Finset.mem_union,not_or] at yab
  obtain ⟨yx,ya,yb⟩ := yab
  have xy := Ne.symm yx
  have xd : x.addr ∉ names d := Finset.disjoint_left.mp dist (by simp)
  let k := s.heap.insert y.addr (orientedRow dir cy b y d)
  let h := k.insert x.addr (orientedRow dir cx a x (node dir cy b y d))
  let regs := Function.update (Function.update (Function.update s.reg 1 (.ptr x.addr)) 2 (root b)) 0 (.ptr x.addr)
  have mid : k.lookup x.addr=some (orientedRow dir cx a x b) := (Finmap.lookup_insert_of_ne _ xy).trans readX
  have fixed (i) (nx : i≠x.addr) (ny : i≠y.addr) : h.lookup i=s.heap.lookup i :=
    (Finmap.lookup_insert_of_ne _ nx).trans (Finmap.lookup_insert_of_ne _ ny)
  refine ⟨⟨regs,h⟩,?_,?_,by rfl,?_,fixed⟩
  · have eY := update_near dir cy (node dir cx a x b) b y d
    have eX := update_far dir cx a x b (node dir cy b y d)
    rw [root_node] at eX
    simp [rotate,ops,Script.exec,Atom.exec,Assignment.eval,ptr,readY,readX,Store.put,
      eY,show (s.heap.insert y.addr (orientedRow dir cy b y d)).lookup x.addr=_ from mid,eX,h,k,regs]
  · apply stored_node.mpr
    refine ⟨Finmap.lookup_insert _,ha.mono (fun i hi => fixed i (fun e => xa (e ▸ hi)) (fun e => ya (e ▸ hi))),?_⟩
    apply stored_node.mpr
    exact ⟨(Finmap.lookup_insert_of_ne _ yx).trans (Finmap.lookup_insert _),
      hb.mono (fun i hi => fixed i (fun e => xb (e ▸ hi)) (fun e => yb (e ▸ hi))),
      hd.mono (fun i hi => fixed i (fun e => xd (e ▸ hi)) (fun e => yd (e ▸ hi)))⟩
  · intro j hj
    have ne (i : Fin 16) (hi : i.val≤2) : j ≠ i := fun eq => by subst i; omega
    simp [regs,Function.update_of_ne (ne 0 (by decide)),Function.update_of_ne (ne 1 (by decide)),Function.update_of_ne (ne 2 (by decide))]

theorem rotate_runs (s : Mem) (dir : Bool) (cx cy) (a : Tree) (x : Entry) (b : Tree) (y : Entry) (d : Tree)
    (old : Stored s.heap (before dir cx cy a x b y d)) (sep : Separate (before dir cx cy a x b y d))
    (ptr : s.reg 0=.ptr y.addr) :
    ∃ u, ((rotate dir).code 0).Runs s u 10 s.size ∧ u.reg 0=.ptr x.addr ∧
      Stored u.heap (after dir cx cy a x b y d) ∧ Separate (after dir cx cy a x b y d) ∧
      (∀ j : Fin 16, 2<j.val → u.reg j=s.reg j) ∧
      (∀ i, i≠x.addr → i≠y.addr → u.heap.lookup i=s.heap.lookup i) := by
  obtain ⟨u,ev,rep,ptr,regs,frame⟩ := rotate_exec s dir cx cy a x b y d old sep ptr
  exact ⟨u,((rotate dir).sound 0 ev).1,ptr,rep,rotate_separate sep,regs,frame⟩

end DCH.Columns.TreeMachine

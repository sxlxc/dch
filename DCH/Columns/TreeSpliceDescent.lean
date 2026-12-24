module

public import DCH.Columns.TreeSpliceReturn
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Descent down two red-black spines on a common heap. It uses the
original node colors to suspend one or two source records. No new
records are allocated while finding the concatenation point. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open scoped Classical

structure Two (s : Mem) (l r : Tree) (fs : List Crumb) : Prop where
  left : Zipper s l fs
  ptr : s.reg 8=root r
  right : Stored s.heap r
  separate : Separate r
  disjoint : Disjoint (names l) (names r)
  stack : Disjoint (names r) (stackNames fs)

def swapRoots : Code := ops [.assignment (.copy 0 1),.assignment (.copy 8 0),.assignment (.copy 1 8)]
def swapped (s : Mem) := ((s.put 1 (s.reg 0)).put 0 (s.reg 8)).put 8 (s.reg 0)

theorem swap_exec (s : Mem) : swapRoots.exec s=some (swapped s) := by
  simp [swapRoots,ops,Script.exec,Atom.exec,Assignment.eval,swapped,Store.put]

theorem Two.swap {s : Mem} (z : Two s l r fs) : Two (swapped s) r l fs :=
  ⟨⟨z.ptr,z.right,z.separate,z.left.stack,z.stack⟩,z.left.ptr,z.left.stored,z.left.separate,z.disjoint.symm,z.left.disjoint⟩

def JoinHeld (s u : Mem) := ∀ j : Fin 16, 5≤j.val → j≠8 → j≠9 → u.reg j=s.reg j

theorem JoinHeld.trans {s u v : Mem} (a : JoinHeld s u) (b : JoinHeld u v) : JoinHeld s v :=
  fun j hj n8 n9 => (b j hj n8 n9).trans (a j hj n8 n9)

private theorem swap_keeps (s : Mem) : JoinHeld s (swapped s) := by
  intro j hj n8 _
  have n0 : j≠0 := by intro e;subst j;contradiction
  have n1 : j≠1 := by intro e;subst j;contradiction
  simp [swapped,Store.put,n8,n0,n1]

theorem Two.pushLeft (s : Mem) (dir : Bool) (c marker : RBColor) (t : Tree) (v : Entry) (b r : Tree) (fs : List Crumb)
    (z : Two s (node dir c t v b) r fs) :
    let f : Crumb := ⟨dir,marker,v,b⟩
    ∃ u, (suspendAs dir marker).exec s=some u ∧ Two u t r (f::fs) ∧
      Outside s.heap u.heap {v.addr} ∧ JoinHeld s u := by
  obtain ⟨u,ev,zip,frame,keep⟩ := z.left.push dir c marker t v b
  have dj := z.disjoint
  simp only [names_node,Finset.disjoint_insert_left,Finset.disjoint_union_left] at dj
  refine ⟨u,ev,⟨zip,(keep 8 (by decide) (by decide)).trans z.ptr,z.right.mono (fun i hi => frame i ?_),
    z.separate,dj.2.1,?_⟩,frame,fun j hj _ n9 => keep _ hj n9⟩
  · simpa using (show i≠v.addr from fun e => dj.1 (e ▸ hi))
  · simp only [stackNames,Crumb.names,Finset.disjoint_union_right,Finset.disjoint_insert_right]
    exact ⟨⟨dj.1,dj.2.2.symm⟩,z.stack⟩

def pushRight (c : RBColor) : Code := .seq swapRoots (.seq (suspendAs false c) swapRoots)

theorem Two.pushRight (s : Mem) (l : Tree) (c marker : RBColor) (r : Tree) (v : Entry) (d : Tree) (fs : List Crumb)
    (z : Two s l (.node c r v d) fs) :
    let f : Crumb := ⟨false,marker,v,d⟩
    ∃ u, (TreeMachine.pushRight marker).exec s=some u ∧ Two u l r (f::fs) ∧
      Outside s.heap u.heap {v.addr} ∧ JoinHeld s u := by
  obtain ⟨u,ev,zip,frame,keep⟩ := z.swap.pushLeft _ false c marker r v d l fs
  exact ⟨swapped u,by rw [TreeMachine.pushRight,Script.exec,swap_exec,Option.bind_some,Script.exec,ev,Option.bind_some,swap_exec],
    zip.swap,frame,((swap_keeps s).trans keep).trans (swap_keeps u)⟩

inductive JoinMove : Tree → Tree → Tree → Tree → JoinFrame → Prop
  | pair (c) (a : Tree) (x : Entry) (b d : Tree) (y : Entry) (e : Tree) :
    JoinMove (.node c a x b) (.node c d y e) b d (.pair c a x y e)
  | left (a : Tree) (x : Entry) (b d : Tree) (y : Entry) (e : Tree) :
    JoinMove (.node red a x b) (.node black d y e) b (.node black d y e) (.one true x a)
  | right (a : Tree) (x : Entry) (b d : Tree) (y : Entry) (e : Tree) :
    JoinMove (.node black a x b) (.node red d y e) (.node black a x b) d (.one false y e)

theorem JoinMove.append {l r a b f} (m : JoinMove l r a b f) : f.apply (a.append b)=l.append r := by
  cases m with
  | pair c =>
    cases c <;> (conv_rhs => rw [RBNode.append.eq_def]; dsimp only)
    all_goals cases a.append b with | nil => rfl | node k l v r => cases k <;> rfl
  | left => symm;rw [RBNode.append.eq_def];rfl
  | right => symm;rw [RBNode.append.eq_def];rfl

theorem JoinMove.depth {l r a b f} (m : JoinMove l r a b f) : a.depth+b.depth+1≤l.depth+r.depth := by
  cases m <;> simp only [RBNode.depth] <;> omega

theorem JoinMove.owned {l r a b f} (m : JoinMove l r a b f) :
    stackNames f.crumbs∪names a∪names b=names l∪names r := by
  cases m <;> ext <;> simp [JoinFrame.crumbs,stackNames,Crumb.names,names] <;> tauto

def bothPush (c : RBColor) := Script.seq (suspendAs true c) (pushRight black)
def readColors : Code := ops [.read 0 0 1,.read 8 0 2]
def advance : Code := .seq readColors (.branch (.equal 1 2)
  (.branch (.equal 1 15) (bothPush black) (bothPush red))
  (.branch (.equal 1 15) (pushRight red) (suspendAs true red)))

def colored (s : Mem) (c d : RBColor) := (s.put 1 (colorWord c)).put 2 (colorWord d)

private theorem Two.colors {s : Mem} {c a x b d e y g fs}
    (z : Two s (.node c a x b) (.node d e y g) fs) : readColors.exec s=some (colored s c d) := by
  have ⟨lx,_,_⟩ := stored_node (dir:=false) |>.mp z.left.stored
  have ⟨ry,_,_⟩ := stored_node (dir:=false) |>.mp z.right
  simp [readColors,ops,Script.exec,Atom.exec,z.left.ptr,z.ptr,root,lx,ry,orientedRow,record,
    IntervalTree.BTree.Addressed.DirectoryMachine.row,colored,Store.put]

private theorem Two.colored (s : Mem) (l r : Tree) (fs : List Crumb) (c d : RBColor)
    (z : Two s l r fs) : Two (TreeMachine.colored s c d) l r fs :=
  ⟨⟨z.left.ptr,z.left.stored,z.left.separate,z.left.stack,z.left.disjoint⟩,z.ptr,z.right,z.separate,z.disjoint,z.stack⟩

private theorem color_keeps (s : Mem) (c d : RBColor) : JoinHeld s (colored s c d) := by
  intro j hj _ _
  have n1 : j≠1 := by intro e;subst j;contradiction
  have n2 : j≠2 := by intro e;subst j;contradiction
  simp [colored,Store.put,n1,n2]

theorem advance_exec {s : Mem} {l r a b f fs} (move : JoinMove l r a b f)
    (z : Two s l r fs) (null : s.reg 15=.nil) :
    ∃ u, advance.exec s=some u ∧ Two u a b (f.crumbs++fs) ∧
      Outside s.heap u.heap (names l∪names r) ∧ JoinHeld s u := by
  cases move with
  | pair c a x b d y e =>
    let m := colored s c c
    have pairs := z.colored s _ _ fs c c
    obtain ⟨w,first,mid,frame,keep⟩ := pairs.pushLeft m true c c _ _ _ _ fs
    obtain ⟨u,second,out,frame',keep'⟩ := mid.pushRight w _ c black _ _ _ _
    have both : (bothPush c).exec m=some u := by rw [bothPush,Script.exec,first,Option.bind_some,second]
    refine ⟨u,?_,out,frame.compose frame' (by intro i hi;simp_all [names]) (by intro i hi;simp_all [names]),
      ((color_keeps s c c).trans keep).trans keep'⟩
    rw [advance,Script.exec,z.colors,Option.bind_some]
    cases c <;> simpa [Script.exec,Comparison.target,m,colored,Store.put,colorWord,null] using both
  | left a x b d y e =>
    have pre := z.colored s _ _ fs red black
    obtain ⟨u,ev,out,frame,keep⟩ := pre.pushLeft _ true red red _ _ _ _ fs
    refine ⟨u,?_,out,fun i hi => frame _ (fun hit => hi (by simp_all [names])),(color_keeps s red black).trans keep⟩
    rw [advance,Script.exec,z.colors,Option.bind_some]
    simpa [Script.exec,Comparison.target,colored,Store.put,colorWord,null] using ev
  | right a x b d y e =>
    have pre := z.colored s _ _ fs black red
    obtain ⟨u,ev,out,frame,keep⟩ := pre.pushRight _ _ red red _ _ _ fs
    refine ⟨u,?_,out,fun i hi => frame _ (fun hit => hi (by simp_all [names])),(color_keeps s black red).trans keep⟩
    rw [advance,Script.exec,z.colors,Option.bind_some]
    simpa [Script.exec,Comparison.target,colored,Store.put,colorWord,null] using ev

end DCH.Columns.TreeMachine

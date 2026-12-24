module

public import DCH.Columns.TreeRewrite
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Insertion rebalancing at an edited child. The two orientations share
one program. It implements both single- and double-rotation cases of
the red-black tree used by the incremental upper chain. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open scoped Classical

def child (dir : Bool) : Tree → Tree
  | .nil => .nil
  | .node _ l _ r => if dir then r else l

@[simp] theorem child_near : child dir (node dir c a v b)=a := by cases dir <;> rfl
@[simp] theorem child_far : child (!dir) (node dir c a v b)=b := by cases dir <;> rfl
@[simp] theorem node_red : (node dir c a v b).isRed=c := by cases dir <;> rfl

def atPath : List Bool → Tree → Tree
  | [],t => t
  | d::ds,t => atPath ds (child d t)

@[simp] theorem path_nil (ds : List Bool) : atPath ds .nil=.nil := by induction ds <;> simp_all [atPath,child]

/-- Follow at most two child links for insertion repair. A missing link
has the same black color as an external leaf. -/
def colorWalk : List Bool → Code
  | [] => .branch (.equal 1 2) .skip (load 1 0 1)
  | d::ds => .branch (.equal 1 2) .skip (.seq (load 1 (side d) 1) (colorWalk ds))

theorem colorWalk_exec (ds : List Bool) (s : Mem) (t : Tree)
    (rep : Stored s.heap t) (ptr : s.reg 1=root t) (null : s.reg 2=.nil) :
    (colorWalk ds).exec s=some (s.put 1 (colorWord (atPath ds t).isRed)) := by
  induction ds generalizing s t with
  | nil =>
    cases rep with
    | nil =>
      have id : s.put 1 Word.nil=s := by
        cases s with | mk regs hp => exact congrArg (fun r => Store.mk r hp) (Function.update_eq_self_iff.mpr ptr.symm)
      simp [colorWalk,Script.exec,Comparison.target,ptr,null,atPath,root,colorWord,isRed,id]
    | @node c l v r rd _ _ =>
      simp [colorWalk,Script.exec,Comparison.target,ptr,null,root,load,Atom.exec,rd,record,atPath,isRed,
        IntervalTree.BTree.Addressed.DirectoryMachine.row]
  | cons d ds ih =>
    cases rep with
    | nil =>
      have id : s.put 1 Word.nil=s := by
        cases s with | mk regs hp => exact congrArg (fun r => Store.mk r hp) (Function.update_eq_self_iff.mpr ptr.symm)
      simp [colorWalk,Script.exec,Comparison.target,ptr,root,null,atPath,child,colorWord,isRed,id]
    | @node c l v r rd hl hr =>
      let u := s.put 1 (root (child d (.node c l v r)))
      have read : (load 1 (side d) 1 : Code).exec s=some u := by
        cases d <;> simp [load,Script.exec,Atom.exec,ptr,root,rd,u,child,side,record,
          IntervalTree.BTree.Addressed.DirectoryMachine.row]
      have sub : Stored u.heap (child d (.node c l v r)) := by cases d <;> assumption
      have p : u.reg 1=root (child d (.node c l v r)) := by simp [u,Store.put]
      have step := ih u _ sub p null
      rw [colorWalk,Script.exec]
      have test : (Comparison.equal 1 2).target s=some false := by simp [Comparison.target,ptr,null,root]
      rw [test]
      change ((load 1 (side d) 1 : Code).exec s).bind (colorWalk ds).exec=_
      rw [read,Option.bind_some,step]
      simp [u,Store.put,atPath]

def chooseRed (ds : List Bool) (yes no : Code) : Code :=
  .seq (ops [.assignment (.copy 0 1),.assignment (.clear 2)])
    (.seq (colorWalk ds) (.branch (.equal 1 2) no yes))

theorem chooseRed_rewrite (ds : List Bool) (h : 3 ≤ n)
    (yes : (atPath ds t).isRed=red → Rewrite P n t v)
    (no : (atPath ds t).isRed=black → Rewrite Q n t v) :
    Rewrite (chooseRed ds P Q) n t v := by
  have selected : Rewrite (match (atPath ds t).isRed with | red => P | black => Q) n t v := by
    cases z : (atPath ds t).isRed
    · exact yes z
    · exact no z
  refine ⟨selected.keys,selected.separate,fun s rep sep ptr => ?_⟩
  let m := (s.put 1 (s.reg 0)).put 2 .nil
  let u := m.put 1 (colorWord (atPath ds t).isRed)
  have prep : (ops [.assignment (.copy 0 1),.assignment (.clear 2)] : Code).exec s=some m := rfl
  have ev := colorWalk_exec ds m t rep ptr (by rfl)
  obtain ⟨w,run,r,stored,keep,frame⟩ := selected.exec u rep sep ptr
  refine ⟨w,?_,r,stored,fun j hj => (keep _ hj).trans ?_,frame⟩
  · rw [chooseRed,Script.exec,prep,Option.bind_some,Script.exec,ev,Option.bind_some,Script.exec]
    cases z : (atPath ds t).isRed <;> simp [z] at run <;>
      simpa [Comparison.target,u,m,Store.put,z,colorWord] using run
  · have h1 : j≠1 := by intro e;subst j;change n ≤ 1 at hj;omega
    have h2 : j≠2 := by intro e;subst j;change n ≤ 2 at hj;omega
    simp [u,m,Store.put,h1,h2]

def blackChildren (dir : Bool) := Script.seq (whenChild dir 3 (paint black)) (whenChild (!dir) 3 (paint black))

theorem blackChildren_rewrite (dir : Bool) (c) (a : Tree) (v : Entry) (b : Tree) :
    Rewrite (blackChildren dir) 4 (node dir c a v b) (node dir c (painted black a) v (painted black b)) := by
  have first := (paint_rewrite black a).child dir 3 (by decide) (by decide) c v b
  have second := (paint_rewrite black b).child (!dir) 3 (by decide) (by decide) c v (painted black a)
  cases dir <;> exact first.seq second

def single (dir : Bool) : Code := .seq (rotate dir) (blackChildren dir)
def double (dir : Bool) : Code := .seq (whenChild dir 3 (rotate (!dir))) (single dir)

def rebalance (dir : Bool) : Code :=
  chooseRed [dir] (chooseRed [dir,dir] (single dir)
    (chooseRed [dir,!dir] (double dir) .skip)) .skip

private theorem single_rewrite (dir : Bool) (a b c d : Tree) (x y z : Entry) :
    Rewrite (single dir) 4 (node dir black (node dir red (node dir red a x b) y c) z d)
      (node dir red (node dir black a x b) y (node dir black c z d)) := by
  have turn := (rotation dir red black (node dir red a x b) y c z d).weaken (by decide : 3≤4)
  have paint_ := blackChildren_rewrite dir red (node dir red a x b) y (node dir black c z d)
  simpa only [before,after,single,painted_node] using turn.seq paint_

private theorem double_rewrite (dir : Bool) (a b c d : Tree) (x y z : Entry) :
    Rewrite (double dir) 4 (node dir black (node dir red a x (node dir red b y c)) z d)
      (node dir red (node dir black a x b) y (node dir black c z d)) := by
  have flip := (rotation (!dir) red red c y b x a).child dir 3 (by decide) (by decide) black z d
  have turn := single_rewrite dir a b c d x y z
  cases dir <;> exact flip.seq turn

def balanced (dir : Bool) (a : Tree) (v : Entry) (b : Tree) :=
  if dir then balance2 b v a else balance1 a v b

theorem rebalance_rewrite (dir : Bool) (a : Tree) (v : Entry) (b : Tree) :
    Rewrite (rebalance dir) 4 (node dir black a v b) (balanced dir a v b) := by
  unfold rebalance
  apply chooseRed_rewrite _ (by decide)
  · intro redA
    simp only [atPath,child_near] at redA
    apply chooseRed_rewrite _ (by decide)
    · intro rr
      simp only [atPath,child_near] at rr
      cases dir <;> cases a <;> simp_all only [isRed,reduceCtorEq]
      all_goals subst_vars
      case false.node l x r => cases l <;> simp_all [child]; subst_vars; exact single_rewrite false ..
      case true.node l x r => cases r <;> simp_all [child]; subst_vars; exact single_rewrite true ..
    · intro blackNear
      simp only [atPath,child_near] at blackNear
      apply chooseRed_rewrite _ (by decide)
      · intro redFar
        simp only [atPath,child_near] at redFar
        cases dir <;> cases a <;> simp_all only [isRed,reduceCtorEq]
        all_goals subst_vars
        case false.node l x r =>
          cases r <;> simp_all [child]
          subst_vars
          cases l <;> simp_all <;> subst_vars <;> exact double_rewrite false ..
        case true.node l x r =>
          cases l <;> simp_all [child]
          subst_vars
          cases r <;> simp_all <;> subst_vars <;> exact double_rewrite true ..
      · intro blackFar
        simp only [atPath,child_near] at blackFar
        suffices eq : balanced dir a v b=node dir black a v b by
          rw [eq]; exact Rewrite.skip _ 4
        cases dir <;> cases a <;> simp_all only [isRed,reduceCtorEq]
        all_goals subst_vars
        all_goals rename_i l x r
        all_goals cases l <;> cases r <;> simp_all [child] <;> subst_vars <;> rfl
  · intro blackA
    simp only [atPath,child_near] at blackA
    cases dir <;> cases a <;> simp_all only [isRed] <;> subst_vars <;> exact Rewrite.skip _ 4

end DCH.Columns.TreeMachine

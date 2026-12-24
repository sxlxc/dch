module

public import DCH.Columns.TreeInsertModel
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Physical red-black repair after deletion has shortened one child.
Missing children are distinguished from black internal nodes at the
two tests where the deletion algorithm treats them differently. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open scoped Classical

def pointerWalk : List Bool → Code
  | [] => .skip
  | d::ds => .branch (.equal 1 2) .skip (.seq (load 1 (side d) 1) (pointerWalk ds))

theorem pointerWalk_exec (ds : List Bool) (s : Mem) (t : Tree)
    (rep : Stored s.heap t) (ptr : s.reg 1=root t) (null : s.reg 2=.nil) :
    (pointerWalk ds).exec s=some (s.put 1 (root (atPath ds t))) := by
  have self : s.put 1 (root t)=s := by
    cases s with | mk regs heap => exact congrArg (fun r => Store.mk r heap) (Function.update_eq_self_iff.mpr ptr.symm)
  induction ds generalizing s t with
  | nil => simp [pointerWalk,atPath,Script.exec,self]
  | cons d ds ih =>
    cases rep with
    | nil => simp [pointerWalk,Script.exec,Comparison.target,ptr,null,atPath,child,self,root] at *
    | @node c l v r rd hl hr =>
      let u := s.put 1 (root (child d (.node c l v r)))
      have ev : (load 1 (side d) 1 : Code).exec s=some u := by
        cases d <;> simp [load,Script.exec,Atom.exec,ptr,root,rd,u,child,side,record,IntervalTree.BTree.Addressed.DirectoryMachine.row]
      have sub : Stored u.heap (child d (.node c l v r)) := by cases d <;> assumption
      have step := ih u _ sub (by simp [u,Store.put]) null (by simp [u,Store.put])
      have test : (Comparison.equal 1 2).target s=some false := by simp [Comparison.target,ptr,root,null]
      rw [pointerWalk,Script.exec,test]
      change ((load 1 (side d) 1 : Code).exec s).bind (pointerWalk ds).exec=_
      rw [ev,Option.bind_some,step];simp [u,Store.put,atPath]

def choosePresent (ds : List Bool) (yes no : Code) : Code :=
  .seq (ops [.assignment (.copy 0 1),.assignment (.clear 2)])
    (.seq (pointerWalk ds) (.branch (.equal 1 2) no yes))

theorem choosePresent_rewrite (ds : List Bool) (lim : 3≤n)
    (yes : root (atPath ds t) ≠ .nil → Rewrite P n t v)
    (no : root (atPath ds t)=.nil → Rewrite Q n t v) : Rewrite (choosePresent ds P Q) n t v := by
  have branch : Rewrite (if root (atPath ds t)=.nil then Q else P) n t v := by
    split <;> first | apply no (by assumption) | apply yes (by assumption)
  refine ⟨branch.keys,branch.separate,fun s rep sep ptr => ?_⟩
  let m := (s.put 1 (s.reg 0)).put 2 .nil
  let u := m.put 1 (root (atPath ds t))
  have prep : (ops [.assignment (.copy 0 1),.assignment (.clear 2)] : Code).exec s=some m := rfl
  have ev := pointerWalk_exec ds m t rep ptr (by rfl)
  obtain ⟨w,run,r,stored,keep,frame⟩ := branch.exec u rep sep ptr
  refine ⟨w,?_,r,stored,fun j hj => (keep _ hj).trans ?_,frame⟩
  · rw [choosePresent,Script.exec,prep,Option.bind_some,Script.exec,ev,Option.bind_some,Script.exec]
    by_cases eq : root (atPath ds t)=.nil <;> simp only [eq,reduceIte] at run <;>
      simpa [Comparison.target,u,m,Store.put,eq] using run
  · have h1 : j≠1 := by intro e;subst j;change n ≤ 1 at hj;omega
    have h2 : j≠2 := by intro e;subst j;change n ≤ 2 at hj;omega
    simp [u,m,Store.put,h1,h2]

def chooseBlack (ds : List Bool) (yes no : Code) := choosePresent ds (chooseRed ds no yes) no

theorem chooseBlack_rewrite (ds : List Bool) (lim : 3≤n)
    (yes : (atPath ds t).isBlack=black → Rewrite P n t v)
    (no : (atPath ds t).isBlack=red → Rewrite Q n t v) : Rewrite (chooseBlack ds P Q) n t v := by
  apply choosePresent_rewrite _ lim
  · intro present
    apply chooseRed_rewrite _ lim
    · intro h;apply no;cases e : atPath ds t <;> simp_all [isBlack,isRed,root]
    · intro h;apply yes;cases e : atPath ds t <;> simp_all [isBlack,isRed,root]
  · intro absent;apply no;cases e : atPath ds t <;> simp_all [isBlack,root]

def redParent (dir : Bool) : Code := .seq (paint red) (whenChild dir 3 (paint black))

def liftSibling (dir : Bool) : Code := .seq (paint black) (.seq (whenChild (!dir) 3 (paint red)) (rebalance (!dir)))

def farRotate (dir : Bool) : Code :=
  .seq (whenChild (!dir) 3 (rotate dir)) (.seq (rotate (!dir))
    (.seq (redParent dir) (whenChild (!dir) 4 (liftSibling dir))))

def underflow (dir : Bool) : Code :=
  chooseRed [dir] (redParent dir)
    (chooseBlack [!dir] (liftSibling dir) (chooseRed [!dir]
      (chooseBlack [!dir,dir] (farRotate dir) (paint red)) (paint red)))

private theorem redParent_ok (dir : Bool) (c : RBColor) (l : Tree) (v : Entry) (r : Tree) :
    Rewrite (redParent dir) 4 (node dir c l v r) (node dir red (painted black l) v r) := by
  have p := (paint_rewrite red (node dir c l v r)).weaken (by decide : 3≤4)
  rw [painted_node] at p
  exact p.seq ((paint_rewrite black l).child dir 3 (by decide) (by decide) red v r)

private theorem liftSibling_ok (dir : Bool) (c : RBColor) (l : Tree) (v : Entry) (r : Tree) :
    Rewrite (liftSibling dir) 4 (node dir c l v r) (balanced (!dir) (painted red r) v l) := by
  have p := (paint_rewrite black (node dir c l v r)).weaken (by decide : 3≤4)
  rw [painted_node] at p
  have child_ := (paint_rewrite red r).child (!dir) 3 (by decide) (by decide) black v l
  have balance := rebalance_rewrite (!dir) (painted red r) v l
  cases dir <;> exact p.seq (child_.seq balance)

private theorem farRotate_ok (dir : Bool) (parent : RBColor) (l a b c : Tree) (v y z : Entry) :
    Rewrite (farRotate dir) 5 (node dir parent l v (node dir red (node dir black a y b) z c))
      (node dir red (node dir black l v a) y (balanced (!dir) (painted red c) z b)) := by
  have flip := (rotation dir black red a y b z c).child (!dir) 3 (by decide) (by decide) parent v l
  have around := (rotation (!dir) black parent (node dir red b z c) y a v l).weaken (by decide : 3≤5)
  have recolor := (redParent_ok dir black (node dir parent l v a) y (node dir red b z c)).weaken (by decide : 4≤5)
  rw [painted_node] at recolor
  have finish := (liftSibling_ok dir red b z c).child (!dir) 4 (by decide) (by decide) red y (node dir black l v a)
  cases dir <;> exact (flip.weaken (by decide : 4≤5)).seq (around.seq (recolor.seq finish))

def contracted (dir : Bool) (a : Tree) (v : Entry) (b : Tree) :=
  if dir then balRight b v a else balLeft a v b

theorem underflow_rewrite (dir : Bool) (col : RBColor) (a : Tree) (v : Entry) (b : Tree) :
    Rewrite (underflow dir) 5 (node dir col a v b) (contracted dir a v b) := by
  unfold underflow
  apply chooseRed_rewrite _ (by decide)
  · intro hit
    simp only [atPath,child_near] at hit
    cases a <;> simp_all only [isRed,reduceCtorEq]
    subst_vars
    cases dir <;> exact (redParent_ok _ ..).weaken (by decide : 4≤5)
  · intro near
    simp only [atPath,child_near] at near
    apply chooseBlack_rewrite _ (by decide)
    · intro hit
      simp only [atPath,child_far] at hit
      cases b <;> simp_all only [isBlack,reduceCtorEq]
      subst_vars
      cases dir <;> cases a <;> simp_all only [isRed] <;> subst_vars <;> exact (liftSibling_ok _ ..).weaken (by decide : 4≤5)
    · intro far
      simp only [atPath,child_far] at far
      apply chooseRed_rewrite _ (by decide)
      · intro redFar
        simp only [atPath,child_far] at redFar
        apply chooseBlack_rewrite _ (by decide)
        · intro mid
          simp only [atPath,child_far] at mid
          cases b <;> simp_all only [isRed,isBlack,reduceCtorEq]
          subst_vars
          rename_i l z r
          cases dir <;> simp only [child,Bool.false_eq_true,ite_false,ite_true] at mid
          · cases l <;> simp_all only [reduceCtorEq];subst_vars
            cases a <;> simp_all only <;> subst_vars <;> cases r <;> exact farRotate_ok false ..
          · cases r <;> simp_all only [reduceCtorEq];subst_vars
            cases a <;> simp_all only <;> subst_vars <;> cases l <;> exact farRotate_ok true ..
        · intro mid
          simp only [atPath,child_far] at mid
          suffices eq : contracted dir a v b=painted red (node dir col a v b) by
            rw [eq];exact (paint_rewrite _ _).weaken (by decide : 3≤5)
          cases b <;> simp_all only [isRed,isBlack,reduceCtorEq]
          subst_vars
          rename_i l z r
          cases dir <;> simp only [child,Bool.false_eq_true,ite_false,ite_true] at mid
          · cases l <;> cases a <;> simp_all only <;> subst_vars <;> rfl
          · cases r <;> cases a <;> simp_all only <;> subst_vars <;> rfl
      · intro blackFar
        simp only [atPath,child_far] at blackFar
        cases b with
        | nil => cases a <;> simp_all only [isRed] <;> subst_vars <;> cases dir <;>
            exact (paint_rewrite _ _).weaken (by decide : 3≤5)
        | node c l x r => simp_all [isRed,isBlack]

end DCH.Columns.TreeMachine

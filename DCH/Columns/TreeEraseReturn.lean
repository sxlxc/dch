module

public import DCH.Columns.TreeSplice
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Follow the same reversed path as insertion, repairing deletion
underflows. Register thirteen tracks the original color of the child
that has just returned. That color belongs to the original search path
and is independent of the shape or color of its replacement. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open scoped Classical

def Crumb.shrink (f : Crumb) (was : RBColor) (t : Tree) := match was with
  | red => node f.dir red t f.parent f.sibling
  | black => contracted f.dir t f.parent f.sibling

def fixShort (dir : Bool) : Code := .branch (.equal 13 15) (underflow dir) (paint red)

private theorem fixShort_ok (s : Mem) (f : Crumb) (was : RBColor) (t : Tree) (fs : List Crumb)
    (zip : Zipper s (f.join t) fs) (bit : s.reg 13=colorWord was) (zero : s.reg 15=.nil) :
    ∃ u, (savingHead (fixShort f.dir)).exec s=some u ∧ Zipper u (f.shrink was t) fs ∧
      Outside s.heap u.heap (names (f.join t)) ∧ Held s u := by
  cases was with
  | red =>
    obtain ⟨u,ev,more,frame,keep⟩ := zip.rewrite ((paint_rewrite red _).weaken (by decide : 3≤5))
    refine ⟨u,?_,?_,frame,keep⟩
    · simpa [savingHead,fixShort,assign,Script.exec,Comparison.target,Atom.exec,Assignment.eval,bit,zero,
        Store.put,colorWord] using ev
    · simpa only [Crumb.join,painted_node,Crumb.shrink] using more
  | black =>
    obtain ⟨u,ev,more,frame,keep⟩ := zip.rewrite (underflow_rewrite f.dir f.color t f.parent f.sibling)
    exact ⟨u,by simpa [savingHead,fixShort,assign,Script.exec,Comparison.target,Atom.exec,Assignment.eval,
      bit,zero,Store.put,colorWord] using ev,more,frame,keep⟩

def remember (c : RBColor) : Code := match c with | red => set 13 1 | black => assign (.clear 13)
def eraseStep (dir : Bool) (c : RBColor) :=
  Script.seq (restore dir c) (.seq (savingHead (fixShort dir)) (remember c))

def EraseHeld (s u : Mem) := ∀ j : Fin 16, 5≤j.val → j≠9 → j≠13 → u.reg j=s.reg j

private theorem eraseStep_exec (s : Mem) (f : Crumb) (was : RBColor) (t : Tree) (fs : List Crumb)
    (zip : Zipper s t (f::fs)) (bit : s.reg 13=colorWord was) (zero : s.reg 15=.nil) :
    ∃ u, (eraseStep f.dir f.color).exec s=some u ∧ Zipper u (f.shrink was t) fs ∧ u.reg 13=colorWord f.color ∧
      Outside s.heap u.heap (names (f.join t)) ∧ EraseHeld s u := by
  obtain ⟨m,r₁,one,f₁,k₁⟩ := zip.link
  obtain ⟨b,r₂,two,f₂,k₂⟩ := fixShort_ok m f was t fs one ((k₁ 13 (by decide) (by decide)).trans bit) ((k₁ 15 (by decide) (by decide)).trans zero)
  let u := b.put 13 (colorWord f.color)
  have tagExec : (remember f.color).exec b=some u := by cases e : f.color <;> simp [remember,u,e,colorWord,Merger.Physical.BridgeCode.set,assign,Script.exec,Atom.exec,Assignment.eval]
  refine ⟨u,by rw [eraseStep,Script.exec,r₁,Option.bind_some,Script.exec,r₂,Option.bind_some,tagExec],
    ⟨two.ptr,two.stored,two.separate,two.stack,two.disjoint⟩,by simp [u,Store.put],?_,?_⟩
  · exact f₁.compose f₂ (f.names_join t ▸ Finset.subset_union_left) (Finset.Subset.refl _)
  · intro j hj n9 n13
    exact (Function.update_of_ne n13 ..).trans ((k₂ _ hj n9).trans (k₁ _ hj n9))

def erasePop : Code :=
  .seq (load 4 0 1) (caseTag 0 (eraseStep false red) (caseTag 1 (eraseStep false black)
    (caseTag 2 (eraseStep true red) (eraseStep true black))))

theorem erasePop_exec (s : Mem) (f : Crumb) (was : RBColor) (t : Tree) (fs : List Crumb)
    (zip : Zipper s t (f::fs)) (bit : s.reg 13=colorWord was) (zero : s.reg 15=.nil) :
    ∃ u, erasePop.exec s=some u ∧ Zipper u (f.shrink was t) fs ∧ u.reg 13=colorWord f.color ∧
      Outside s.heap u.heap (names (f.join t)) ∧ EraseHeld s u := by
  let k := min 2 (tag f.dir f.color)
  let z := (s.put 1 (.scalar (tag f.dir f.color))).put 2 (.scalar k)
  have zz : Zipper z t (f::fs) := ⟨zip.ptr,zip.stored,zip.separate,zip.stack,zip.disjoint⟩
  obtain ⟨u,ev,out,remembered,frame,keep⟩ := eraseStep_exec z f was t fs zz bit zero
  refine ⟨u,?_,out,remembered,frame,?_⟩
  · have frames := zip.stack
    generalize st : s.reg 4=w at frames
    cases frames with
    | @cons _ tail _ rd _ _ _ _ _ =>
      have first : f.record tail 0=.scalar (tag f.dir f.color) := rfl
      obtain ⟨dir,c,v,b⟩ := f
      cases dir <;> cases c <;> simpa [erasePop,caseTag,load,Merger.Physical.BridgeCode.set,assign,Script.exec,
        Atom.exec,Assignment.eval,Comparison.target,st,rd,first,tag,Store.put,z,k] using ev
  · intro j hj n9 n13
    have n1 : j≠1 := by intro e;subst j;contradiction
    have n2 : j≠2 := by intro e;subst j;contradiction
    exact (keep _ hj n9 n13).trans (by simp [z,Store.put,n1,n2])

def eraseRecover : List Crumb → RBColor → Tree → Tree
  | [],_,t => t
  | f::fs,was,t => eraseRecover fs f.color (f.shrink was t)

theorem Crumb.shrink_keys (f : Crumb) (was : RBColor) (t : Tree) :
    TreeMachine.names (f.shrink was t)=TreeMachine.names (f.join t) := by
  cases was with
  | red => simp [shrink,join]
  | black => exact (underflow_rewrite f.dir f.color t f.parent f.sibling).keys

theorem eraseRecover_names (fs : List Crumb) (c : RBColor) (t : Tree) :
    names (eraseRecover fs c t)=stackNames fs∪names t := by
  induction fs generalizing c t with
  | nil => simp [eraseRecover,stackNames]
  | cons f fs ih => rw [eraseRecover,ih,f.shrink_keys,f.names_join,stackNames];ac_rfl

def eraseBody := Script.seq erasePop (mark 4)
def eraseLoop : Routine 16 4 := .repeatWhile active 0 (eraseBody.code 0)
def eraseReturn : Routine 16 4 := .seq 0 ((mark 4).code 0) eraseLoop

private theorem eraseLoop_runs (s : Mem) (fs : List Crumb) (t : Tree) (was : RBColor) (zip : Zipper s t fs)
    (bit : s.reg 13=colorWord was) (zero : s.reg 15=.nil) (flag : active.target s=some (decide (s.reg 4≠.nil))) :
    ∃ u, eraseLoop.Runs s u ((eraseBody.cost+2)*fs.length+1) s.size ∧
      Zipper u (eraseRecover fs was t) [] ∧ Outside s.heap u.heap (stackNames fs∪names t) := by
  induction fs generalizing s t was with
  | nil =>
    have st := zip.stack
    generalize eq : s.reg 4=w at st
    cases st
    exact ⟨s,Routine.while_done (by simpa [eq] using flag),zip,fun _ _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨z,ev,ok,mem,frame,keep⟩ := erasePop_exec s f was t fs zip bit zero
    let m := marked z (z.reg 4)
    have next : Zipper m (f.shrink was t) fs := ⟨ok.ptr,ok.stored,ok.separate,ok.stack,ok.disjoint⟩
    have exec : eraseBody.exec s=some m := by simp only [eraseBody,Script.exec,ev,Option.bind_some,mark_exec z 4 (by decide),m]
    obtain ⟨u,run,done_,fr⟩ := ih m _ _ next mem ((keep 15 (by decide) (by decide) (by decide)).trans zero) (active_marked z _)
    have st := zip.stack
    have go : active.target s=some true := by
      generalize eq : s.reg 4=w at st flag
      cases st;simpa using flag
    obtain ⟨body,size⟩ := eraseBody.sound 0 exec
    have walk := Routine.while_step go body run
    refine ⟨u,walk.mono (by rw [List.length_cons,Nat.mul_succ];omega) (by simp [size]),done_,?_⟩
    apply frame.compose fr <;> intro i hi <;>
      simp only [Crumb.shrink_keys,Crumb.names_join,stackNames,Finset.mem_union] at hi ⊢ <;> tauto

theorem eraseReturn_runs (s : Mem) (fs : List Crumb) (t : Tree) (was : RBColor) (zip : Zipper s t fs)
    (bit : s.reg 13=colorWord was) (zero : s.reg 15=.nil) :
    ∃ u, eraseReturn.Runs s u ((mark 4).cost+1+((eraseBody.cost+2)*fs.length+1)) s.size ∧
      Zipper u (eraseRecover fs was t) [] ∧ Outside s.heap u.heap (stackNames fs∪names t) := by
  let m := marked s (s.reg 4)
  have zm : Zipper m t fs := ⟨zip.ptr,zip.stored,zip.separate,zip.stack,zip.disjoint⟩
  obtain ⟨u,run,out,fr⟩ := eraseLoop_runs m fs t was zm bit zero (active_marked s _)
  exact ⟨u,(Routine.seq_runs 0 (((mark 4).sound 0 (mark_exec s 4 (by decide))).1) run).mono le_rfl (max_self _).le,out,fr⟩

end DCH.Columns.TreeMachine

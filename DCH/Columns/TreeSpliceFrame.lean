module

public import DCH.Columns.TreeUnderflow
import Mathlib.Tactic

/-! The two kinds of stack frame for the red-black concatenation used on
deletion. A mixed-color descent suspends a single red node. A descent
through two equally colored roots suspends both, marking the inner frame
black and recovering the original color from the outer frame. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open scoped Classical

def retag (dir : Bool) (c : RBColor) : Code := .seq (set 3 (tag dir c)) (.atom (.write 4 0 3))

theorem retag_exec (s : Mem) (f : Crumb) (tail : Word) (c : RBColor)
    (rd : s.heap.lookup f.parent.addr=some (f.record tail)) (ptr : s.reg 4=.ptr f.parent.addr) :
    let f' := {f with color:=c}
    ∃ u, (retag f.dir c).exec s=some u ∧ u.heap=s.heap.insert f.parent.addr (f'.record tail) ∧
      ∀ j : Fin 16, j≠3 → u.reg j=s.reg j := by
  let u : Mem := ⟨Function.update s.reg 3 (.scalar (tag f.dir c)),s.heap.insert f.parent.addr (({f with color:=c} : Crumb).record tail)⟩
  have eq : Function.update (f.record tail) 0 (.scalar (tag f.dir c))=({f with color:=c} : Crumb).record tail := by
    funext j;fin_cases j <;> rfl
  exact ⟨u,by simp [retag,Merger.Physical.BridgeCode.set,assign,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,rd,eq,u],
    rfl,fun _ ne => Function.update_of_ne ne ..⟩

def suspendAs (dir : Bool) (c : RBColor) := Script.seq (suspend dir) (retag dir c)

theorem suspendAs_exec (s : Mem) (f : Crumb) (t : Tree) (tail : Word) (c : RBColor)
    (read : s.heap.lookup f.parent.addr=some (orientedRow f.dir f.color t f.parent f.sibling))
    (ptr : s.reg 0=.ptr f.parent.addr) (stk : s.reg 4=tail) :
    ∃ u, (suspendAs f.dir c).exec s=some u ∧ u.reg 0=root t ∧ u.reg 4=.ptr f.parent.addr ∧
      u.heap=s.heap.insert f.parent.addr (({f with color:=c} : Crumb).record tail) ∧
      ∀ j : Fin 16, 5≤j.val → j≠9 → u.reg j=s.reg j := by
  obtain ⟨m,go,rt,head,heap,keep⟩ := suspend_exec s f t tail read ptr stk
  obtain ⟨u,ev,h,pres⟩ := retag_exec m f tail c (heap ▸ Finmap.lookup_insert _) head
  exact ⟨u,by simp only [suspendAs,Script.exec,go,Option.bind_some,ev],(pres 0 (by decide)).trans rt,
    (pres 4 (by decide)).trans head,by rw [h,heap,Finmap.insert_insert],
    fun j hi n9 => (pres j (by intro e;subst j;contradiction)).trans (keep _ hi n9)⟩

/-- Restore one suspended node. All remaining frames and data records
survive, including when the two subtrees are empty. -/
theorem link_exec (s : Mem) (f : Crumb) (t : Tree) (tail : Word)
    (read : s.heap.lookup f.parent.addr=some (f.record tail)) (ptr : s.reg 0=root t) (stk : s.reg 4=.ptr f.parent.addr)
    (sub : Stored s.heap t) (sib : Stored s.heap f.sibling) (sep : Separate (f.join t)) :
    ∃ u, (restore f.dir f.color).exec s=some u ∧ u.reg 0=root (f.join t) ∧ u.reg 4=tail ∧
      Stored u.heap (f.join t) ∧ (∀ i ∉ f.names,u.heap.lookup i=s.heap.lookup i) ∧
      ∀ j : Fin 16, 5≤j.val → u.reg j=s.reg j := by
  obtain ⟨u,ev,rt,st,heap,keep⟩ := restore_exec s f t tail read ptr stk
  have ne (i) (diff : i≠f.parent.addr) : u.heap.lookup i=s.heap.lookup i := heap ▸ Finmap.lookup_insert_of_ne _ diff
  have ⟨va,vb,_,_,_⟩ := separate_node.mp sep
  exact ⟨u,ev,rt,st,stored_node.mpr ⟨heap ▸ Finmap.lookup_insert _,sub.mono (fun i hi => ne _ (fun e => va (e ▸ hi))),
      sib.mono (fun i hi => ne _ (fun e => vb (e ▸ hi)))⟩,
    fun i hi => ne _ (fun e => hi (by simp [e,Crumb.names])),keep⟩

inductive JoinFrame
  | one (dir : Bool) (v : Entry) (sibling : Tree)
  | pair (c : RBColor) (a : Tree) (x y : Entry) (d : Tree)

/-- Encoding reuses exactly the records of the two suspended roots. -/
def JoinFrame.crumbs : JoinFrame → List Crumb
  | .one dir v b => [⟨dir,red,v,b⟩]
  | .pair c a x y d => [⟨false,black,y,d⟩,⟨true,c,x,a⟩]

def JoinFrame.paired (c : RBColor) (a : Tree) (x y : Entry) (d : Tree) (t : Tree) : Tree :=
  match t with
  | .node red l z r => .node red (.node c a x l) z (.node c r y d)
  | _ => match c with
    | red => .node red a x (.node red t y d)
    | black => balLeft a x (.node black t y d)

def JoinFrame.apply : JoinFrame → Tree → Tree
  | .one dir v b,t => node dir red t v b
  | .pair c a x y d,t => JoinFrame.paired c a x y d t

def promoteMiddle : Code := .seq (whenChild true 3 (rotate false)) (rotate true)

private theorem promote_ok (c : RBColor) (a l r d : Tree) (x y z : Entry) :
    Rewrite promoteMiddle 4 (.node c a x (.node c (.node red l z r) y d))
      (.node red (.node c a x l) z (.node c r y d)) := by
  have inner := (rotation false red c l z r y d).child true 3 (by decide) (by decide) c x a
  have outer := (rotation true red c (.node c r y d) z l x a).weaken (by decide : 3≤4)
  exact inner.seq outer

def finishPair (c : RBColor) : Code :=
  chooseRed [true,false] promoteMiddle (match c with | red => .skip | black => underflow false)

theorem finishPair_ok (c : RBColor) (a : Tree) (x y : Entry) (d t : Tree) :
    Rewrite (finishPair c) 5 (.node c a x (.node c t y d)) (JoinFrame.paired c a x y d t) := by
  apply chooseRed_rewrite _ (by decide)
  · intro eq
    change t.isRed=red at eq
    cases t with
    | nil => contradiction
    | node k l z r => change k=red at eq;subst k;exact (promote_ok c a l r d x y z).weaken (by decide)
  · intro eq
    change t.isRed=black at eq
    cases t with
    | nil => cases c <;> first | exact Rewrite.skip _ _ | exact underflow_rewrite false ..
    | node k l z r =>
      change k=black at eq;subst k
      cases c <;> first | exact Rewrite.skip _ _ | exact underflow_rewrite false ..

end DCH.Columns.TreeMachine

module

public import DCH.Hull.ChartBucketRisePatchChain
import Mathlib.Tactic

/-! One singleton repair at any internal B-tree level. The native code uses
the searcher's own frames for both passes, repairs the selected terminal
and closes all its enclosing forks. It pays the symbolic Page.close clock
and returns without allocating even temporary heap rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


variable {p q lo hi lv rv : ℕ} {s t : Mem}
variable {A B : Finset ℕ} {left_ : Bool} {ptr tail : Word}
open PairPage (mask mask_keep mask_lookup mask_keys)

variable {root : ℕ} {fs : List (Page.Frame α)} {f : Page.Frame α}
open HierarchySeekMachine (flagWord)
open Merger.Physical.BridgeCode (set)

variable {marks : List Mark} {leaf : ℕ} {R : Finset ℕ} {e : Item α}


def edit4 := Routine.seq 0 retrace close
def edit := RecordFields.routine edit4 2
def changed (leaf : ℕ) (R A : Finset ℕ) := R ∪ ({leaf} ∪ A)

theorem edit_stable : RecordFields.Stable edit4 := retrace_stable.seq close_stable _

structure Prepared (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (s : Mem)
    (fs : List (Page.Frame α)) (e : Item α) (root leaf : ℕ) (R A : Finset ℕ) : Prop where
  stage : ∃ptr lo hi marks,Raw s.heap ptr fs R ∧
    Terminal addr slot fb tag (mask s.heap R) leaf A e ∧
    Plan addr slot fb tag (mask (mask s.heap R) {leaf}) root lo hi fs.reverse marks leaf A ∧
    Entry s root lo hi (addr e.data) ptr

def Updated (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (s t : Mem)
    (page : Page α) (root : ℕ) (A : Finset ℕ) :=
  Effect s.heap t.heap A ∧ (∃lo hi,Ready addr slot fb tag t.heap page root lo hi ∧ Input t lo hi .nil) ∧
    ∀j : Fin 32,28 ≤ j.val → t.reg j=s.reg j

theorem edit4_runs (s : Mem) (st : Prepared addr slot fb tag s fs e root leaf R A) :
    ∃t,edit4.Runs s t (186*fs.length+39) s.size ∧
      Updated addr slot fb tag s t (Page.close fs (.tip e)).ret root (changed leaf R A) := by
  obtain ⟨ptr,lo,hi,marks,raw,edge,plan,input⟩ := st.stage
  obtain ⟨m,out,first,next_,path,initial,node,stack,nil_,pass⟩ := retrace_runs s raw edge plan input
  obtain ⟨t,second,eff,done,high⟩ := close_runs m next_ path
    ((pass 28 (by decide)).trans input.page_) node stack nil_
  have size : m.size=s.size := congrArg Finset.card initial.shape
  exact ⟨t,(Routine.seq_runs 0 first second).mono (by omega) (max_le le_rfl size.le),initial.next eff,
    done,fun j hj => (high _ (by omega)).trans (pass _ hj)⟩

theorem edit_runs (s : Wide) (st : Prepared addr slot fb tag (lower s) fs e root leaf R A) :
    ∃t,edit.Runs s t (186*fs.length+39) s.size ∧
      Mutation s.heap t.heap (changed leaf R A) ∧
      Updated addr slot fb tag (lower s) (lower t) (Page.close fs (.tip e)).ret root (changed leaf R A) := by
  obtain ⟨u,go,eff,out,regs⟩ := edit4_runs (lower s) st
  let t := RecordFields.store (Arena.metadata (F:=4) s.heap) u
  have call := edit_stable.runs (Arena.metadata (F:=4) s.heap) go
  have start : RecordFields.store (Arena.metadata (F:=4) s.heap) (lower s)=s :=
    congrArg (PointerMachine.Store.mk s.reg) (Arena.heap_project _)
  have back : lower t=u := congrArg (PointerMachine.Store.mk u.reg) (Arena.project_heap _ _)
  have size : (lower s).size=s.size := congrArg Finset.card (Arena.project_keys _)
  rw [start,size] at call
  refine ⟨t,call,lift eff,?_⟩
  rw [back]
  exact ⟨eff,out,regs⟩

theorem clock (fs : List (Page.Frame α)) (l : Page α) : (Page.close fs l).time=5*fs.length+1 := by
  induction fs generalizing l with
  | nil => rfl
  | cons f fs ih =>
    simp only [Page.close,ih,List.length_cons]
    omega

theorem singleton_runs (s : Wide) (st : Sentinels.Symbolic.RecordKeys.Store α) (g : ℕ)
    (f : Page.Focus α) (loaded : Prepared addr slot fb tag (lower s) f.path e root leaf R A) :
    let answer := st.repair g f (.one e)
    ∃t p,edit.Runs s t (40*answer.time) s.size ∧
      answer.ret=.one ⟨st.arity,p⟩ ∧ Mutation s.heap t.heap (changed leaf R A) ∧
      Updated addr slot fb tag (lower s) (lower t) p root (changed leaf R A) := by
  obtain ⟨t,go,memory,done⟩ := edit_runs s loaded
  refine ⟨t,_,go.mono ?_ le_rfl,rfl,memory,done⟩
  simp only [Sentinels.Symbolic.RecordKeys.Store.repair,clock]
  omega

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch

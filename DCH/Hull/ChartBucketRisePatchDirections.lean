module

public import DCH.Hull.ChartBucketRisePatchClose
import Mathlib.Tactic

/-! The first pass over binary search frames reads the direction and
reverses the existing links. It touches no resident record, allocates
nothing, and retains both private metadata fields. -/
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


namespace Reverse

def read : Code := ops [.read 21 2 25,.write 21 2 24,.assignment (.copy 21 24),.assignment (.copy 25 21)]
def body : Code := .seq read flag
def loop := Routine.repeatWhile test 0 (body.code 0)
def init : Code := .seq (ops [.assignment (.clear 22),.assignment (.clear 24)]) flag
def run : Routine 32 4 := .seq 0 (init.code 0) loop

theorem stable : RecordFields.Stable run :=
  (RecordFields.script_stable _ _).seq ((RecordFields.script_stable _ _).loop _ _) _

structure State (s : Mem) (head acc : Word) : Prop where
  top : s.reg 21=head
  nil_ : s.reg 22=.nil
  prev : s.reg 24=acc
  flag_ : s.reg 23=flagWord head

def Saved (s t : Mem) := ∀j : Fin 32,j.val≤20 ∨ 26≤j.val → t.reg j=s.reg j

variable {acc : Word} {rev : List (Page.Frame α)}

theorem step (s : Mem)
    (head : s.heap.lookup i=some (ρ (PageEditMachine.side f) (.ptr j) tail .nil))
    (st : State s (.ptr i) acc) :
    ∃t,body.exec s=some t ∧ State t tail (.ptr i) ∧ Saved s t ∧
      t.heap.lookup i=some (ρ (PageEditMachine.side f) (.ptr j) acc .nil) ∧
      Effect s.heap t.heap {i} := by
  let m := ((s.put 25 tail).put 24 (.ptr i)).put 21 tail
  let r := ρ (PageEditMachine.side f) (.ptr j) acc .nil
  let u : Mem := ⟨m.reg,s.heap.insert i r⟩
  have set : Function.update (ρ (PageEditMachine.side f) (.ptr j) tail .nil) 2 acc=r := by
    funext k;fin_cases k <;> rfl
  have begin_ : read.exec s=some u := by
    have field : (ρ (PageEditMachine.side f) (.ptr j) tail .nil) 2=tail := rfl
    simp [read,ops,Script.exec,Atom.exec,Assignment.eval,st.top,st.prev,head,field,set,Store.put,m,u]
  have mark : flag.exec u=some (u.put 23 (flagWord tail)) := by
    by_cases z : tail=.nil <;> simp [flag,Comparison.target,Script.exec,Atom.exec,Assignment.eval,
      Merger.Physical.BridgeCode.set,assign,flagWord,z,show u.reg 21=tail from rfl,show u.reg 22=.nil from st.nil_]
  refine ⟨u.put 23 (flagWord tail),by simp [body,Script.exec,begin_,mark],⟨rfl,st.nil_,rfl,rfl⟩,
    ?_,Finmap.lookup_insert _,?_,?_⟩
  · intro v hv
    simp [u,m,Store.put,show v≠25 by omega,show v≠24 by omega,show v≠21 by omega,show v≠23 by omega]
  · have live := Finmap.mem_of_lookup_eq_some head
    ext v
    simp only [Store.put,u,Finmap.mem_keys,Finmap.mem_insert]
    grind
  · intro v hv
    exact Finmap.lookup_insert_of_ne _ (by simpa using hv)

theorem loop_runs (s : Mem) (xs : Raw s.heap ptr fs A) (ys : Raw s.heap acc rev B)
    (free : Disjoint A B) (st : State s ptr acc) :
    ∃t out,loop.Runs s t (16*fs.length+1) s.size ∧ State t .nil out ∧
      Raw t.heap out (fs.reverse++rev) (A∪B) ∧ Effect s.heap t.heap A ∧ Saved s t := by
  induction fs generalizing s ptr acc rev A B with
  | nil =>
    cases xs
    have stop : test.target s=some false := by simp [test,Comparison.target,st.nil_,st.flag_,flagWord]
    exact ⟨s,acc,(Routine.while_done (reg:=0) (body:=body.code 0) stop).mono (by simp) le_rfl,
      st,by simpa using ys,⟨rfl,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  | cons f fs ih =>
    cases xs with
    | @cons i j tail _ _ A head fresh rest =>
      have go : test.target s=some true := by simp [test,Comparison.target,st.nil_,st.flag_,flagWord]
      obtain ⟨t,exec,next_,pass,new_,edit⟩ := step s head st
      have dis := Finset.disjoint_insert_left.mp free
      have right := ys.move (k:=t.heap) (fun n hn => edit.frame _ (by simp;intro e;exact dis.1 (e ▸ hn)))
      have left := rest.move (k:=t.heap) (fun n hn => edit.frame _ (by simp;intro e;exact fresh (e ▸ hn)))
      obtain ⟨u,out,finish,done,rows,eff,high⟩ :=
        ih t left (.cons new_ dis.1 right) (Finset.disjoint_insert_right.mpr ⟨fresh,dis.2⟩) next_
      have first := body.sound 0 exec
      refine ⟨u,out,(Routine.while_step go first.1 finish).mono ?_ ?_,done,?_,?_,
        fun v hv => (high _ hv).trans (pass _ hv)⟩
      · change 11+2+(16*fs.length+1)≤_
        rw [List.length_cons];omega
      · rw [first.2];simp
      · simpa [List.reverse_cons,Finset.insert_union,Finset.union_insert] using rows
      · simpa using edit.next eff

end Reverse

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch

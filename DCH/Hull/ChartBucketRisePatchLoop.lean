module

public import DCH.Hull.ChartBucketRisePatchTrail
import Mathlib.Tactic

/-! A single nonallocating loop closes all saved binary frames. Every
iteration has the same time bound, independently of page arity, and
the call exposes its entire write set. -/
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


def flag : Code := .branch (.equal 21 22) (set 23 1) (assign (.clear 23))
def test : Comparison 32 := .equal 23 22
def body := Routine.seq 0 resolve (flag.code 0)
def loop := Routine.repeatWhile test 0 body
def unwind := Routine.seq 0 (flag.code 0) loop

theorem stable : RecordFields.Stable unwind :=
  (RecordFields.script_stable _ _).seq
    ((resolve_stable.seq (RecordFields.script_stable _ _) _).loop _ _) _

theorem flag_exec (input : Input s lo hi ptr) :
    flag.exec s=some (s.put 23 (flagWord ptr)) := by
  by_cases zero : ptr=.nil <;>
    simp [flag,Script.exec,Comparison.target,input.cursor,input.nil_,flagWord,zero,Merger.Physical.BridgeCode.set,assign,Atom.exec,
      Assignment.eval]

theorem Input.next {w₀ : Word} (input : Input s lo hi ptr) : Input (s.put 23 w₀) lo hi ptr :=
  ⟨input.low,input.high,input.cursor,input.nil_⟩

theorem turn (s : Mem) (path : Trail addr slot fb tag s.heap n ptr (f::fs) A root)
    (data : Ready addr slot fb tag (mask s.heap A) l n lo hi)
    (input : Input s lo hi ptr) :
    ∃t d x y m lower upper tail B,resolve.Runs s t 132 s.size ∧ Changed s.heap t.heap d x y ∧
      A=touch B d x y ∧ Trail addr slot fb tag t.heap m tail fs B root ∧
      Ready addr slot fb tag (mask t.heap B) (f.enclose l) m lower upper ∧
      Input t lower upper tail ∧ ∀j : Fin 32,27 ≤ j.val → t.reg j=s.reg j := by
  cases path with
  | left focus sibling rest =>
    rw [apart] at data
    obtain ⟨t,go,change_,args,out,pass⟩ := resolve_runs s focus.left data sibling input
    exact ⟨t,_,_,_,_,_,_,_,_,go,change_,rfl,rest.mono change_.kept,out,args,pass⟩
  | right focus sibling rest =>
    rw [apart] at data
    obtain ⟨t,go,change_,args,out,pass⟩ := resolve_runs s focus.right sibling data input
    exact ⟨t,_,_,_,_,_,_,_,_,go,change_,rfl,rest.mono change_.kept,out,args,pass⟩

def Done (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (s t : Mem) (page : Page α)
    (root : ℕ) (A : Finset ℕ) :=
  Effect s.heap t.heap A ∧ (∃lo hi,Ready addr slot fb tag t.heap page root lo hi ∧ Input t lo hi .nil) ∧
    ∀j : Fin 32,27 ≤ j.val → t.reg j=s.reg j

theorem loop_runs (s : Mem) (path : Trail addr slot fb tag s.heap n ptr fs A root)
    (data : Ready addr slot fb tag (mask s.heap A) l n lo hi)
    (input : Input s lo hi ptr) (marked : s.reg 23=flagWord ptr) :
    ∃t,loop.Runs s t (140*fs.length+1) s.size ∧
      Done addr slot fb tag s t (Page.close fs l).ret root A := by
  induction fs generalizing s l n ptr lo hi A with
  | nil =>
    cases path
    have stop : test.target s=some false := by simp [test,Comparison.target,marked,input.nil_,flagWord]
    have eq : mask s.heap ∅=s.heap := by
      apply Finmap.ext_lookup
      simp [mask_lookup]
    rw [eq] at data
    exact ⟨s,(Routine.while_done (reg:=0) (body:=body) stop).mono (by simp) le_rfl,
      ⟨rfl,fun _ _ => rfl⟩,⟨_,_,data,input⟩,fun _ _ => rfl⟩
  | cons f fs ih =>
    have go : test.target s=some true := by
      simp [test,Comparison.target,input.nil_,marked,flagWord,path.nonempty]
    obtain ⟨t,d,x,y,m,lower,upper,tail,B,first,change_,rfl,next_,updated,args,pass⟩ :=
      turn s path data input
    let u := t.put 23 (flagWord tail)
    have start := Routine.seq_runs 0 first (flag.sound 0 (flag_exec args)).1
    obtain ⟨out,rest,effect,result,high⟩ := ih u next_ updated args.next rfl
    have size : t.size=s.size := congrArg Finset.card change_.shape
    have same : u.size=s.size := size
    refine ⟨out,(Routine.while_step go start rest).mono ?_ (max_le (max_le le_rfl (max_le le_rfl size.le)) (max_le same.le same.le)),
      effect.join change_,result,?_⟩
    · change 132+1+2+2+(140*fs.length+1)≤_
      rw [List.length_cons];omega
    · intro j hj
      rw [high j hj]
      simp only [u,Store.put,Function.update_of_ne (show j≠23 by omega),pass j hj]

theorem unwind_runs (s : Mem) (path : Trail addr slot fb tag s.heap n ptr fs A root)
    (data : Ready addr slot fb tag (mask s.heap A) l n lo hi)
    (input : Input s lo hi ptr) :
    ∃t,unwind.Runs s t (140*fs.length+4) s.size ∧
      Done addr slot fb tag s t (Page.close fs l).ret root A := by
  let u := s.put 23 (flagWord ptr)
  obtain ⟨t,go,effect,out,high⟩ := loop_runs u path data input.next rfl
  have call := Routine.seq_runs 0 (flag.sound 0 (flag_exec input)).1 go
  refine ⟨t,call.mono ?_ (max_le le_rfl le_rfl),effect,out,?_⟩
  · change 2+1+(140*fs.length+1)≤_;omega
  · intro j hj
    rw [high j hj]
    exact Function.update_of_ne (show j≠23 by omega) _ _

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch

module

public import DCH.Hull.ChartBucketRisePatchWalk
import Mathlib.Tactic

/-! Charge every forward turn over the reversed comparison path and
recover the complete return chain on the final heap. -/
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

variable {marks : List Mark} {leaf : ℕ} {R : Finset ℕ}
namespace Walk

variable {acc : Word} {mark : Mark}

theorem extract {v : Fin 4→Word} (read : (mask h (Insert.insert a R)).lookup n=some v) :
    h.lookup n=some v ∧ a≠n := by
  rw [mask_lookup] at read
  split at read
  · contradiction
  rename_i off
  exact ⟨read,fun eq => off (eq ▸ Finset.mem_insert_self ..)⟩

theorem after {a : ℕ} (effect : Effect h k {a}) (d x y : ℕ) (R : Finset ℕ) :
    Kept (outside (mask h (Insert.insert a R)) d x y) (mask k R) := by
  intro j row hit
  have read := prior _ _ hit
  rw [mask_lookup] at read
  split at read
  · contradiction
  rename_i free
  simp only [Finset.mem_insert,not_or] at free
  rw [mask_lookup,ite_eq_right free.2,effect.frame _ (by simpa using free.1)];exact read

theorem turn (s : Mem) (raw : Raw s.heap ptr (f::fs) R)
    (plan : Plan addr slot fb tag (mask s.heap R) n lo hi (f::fs) (mark::marks) leaf A)
    (old : State s ptr acc n lo hi) :
    ∃t i x lo' hi' tail B R',advance.exec s=some t ∧ Effect s.heap t.heap {i} ∧
      i∉R' ∧ R=Insert.insert i R' ∧ Raw t.heap tail fs R' ∧
      Plan addr slot fb tag (mask t.heap R') x lo' hi' fs marks leaf B ∧
      State t tail (.ptr i) x lo' hi' ∧ t.heap.lookup i=some (mark.data acc) ∧
      ∀j : Fin 32,28 ≤ j.val → t.reg j=s.reg j := by
  cases raw with
  | @cons a b tail _ _ R head free rest =>
    cases plan with
    | left site cut _ down =>
      obtain ⟨nav,vn⟩ := extract (trim _ _ site.nav)
      obtain ⟨cut_,vx⟩ := extract (trim _ _ cut)
      obtain ⟨t,run,args,out,edit,high⟩ := advance_exec (left_:=true) s head nav cut_ vn vx old
      exact ⟨t,a,_,_,_,_,_,_,run,edit,free,rfl,
        rest.move (fun j hj => edit.frame _ (by simp;intro e;exact free (e ▸ hj))),
        down.mono (after edit _ _ _ _),args,out,high⟩
    | right site cut _ down =>
      obtain ⟨nav,vn⟩ := extract (trim _ _ site.nav)
      obtain ⟨cut_,vx⟩ := extract (trim _ _ cut)
      obtain ⟨t,run,args,out,edit,high⟩ := advance_exec (left_:=false) s head nav cut_ vn vx old
      exact ⟨t,a,_,_,_,_,_,_,run,edit,free,rfl,
        rest.move (fun j hj => edit.frame _ (by simp;intro e;exact free (e ▸ hj))),
        down.mono (after edit _ _ _ _),args,out,high⟩

def check : Code := .branch (.equal 24 22) (set 23 1) (assign (.clear 23))
def body : Code := .seq advance check
def loop := Routine.repeatWhile test 0 (body.code 0)
def run := Routine.seq 0 (check.code 0) loop

theorem stable : RecordFields.Stable run :=
  (RecordFields.script_stable _ _).seq ((RecordFields.script_stable _ _).loop _ _) _

theorem checked (st : State s ptr acc n lo hi) :
    check.exec s=some (s.put 23 (flagWord ptr)) := by
  by_cases z : ptr=.nil <;> simp [check,Comparison.target,Script.exec,Atom.exec,Assignment.eval,
    Merger.Physical.BridgeCode.set,assign,flagWord,z,st.top,st.nil_]

theorem State.move {flag_ : Word} (st : State s ptr acc n lo hi) :
    State (s.put 23 flag_) ptr acc n lo hi := ⟨st.top,st.nil_,st.prev,st.node,st.lower,st.upper⟩

def Finished (s t : Mem) (acc : Word) (marks : List Mark) (leaf : ℕ) (R : Finset ℕ) :=
  (∃out l r,State t .nil out leaf l r ∧ Back t.heap acc marks out R) ∧
    Effect s.heap t.heap R ∧ ∀j : Fin 32,28 ≤ j.val → t.reg j=s.reg j

theorem loop_runs (s : Mem) (raw : Raw s.heap ptr fs R)
    (plan : Plan addr slot fb tag (mask s.heap R) n lo hi fs marks leaf A)
    (old : State s ptr acc n lo hi) (flag_ : s.reg 23=flagWord ptr) :
    ∃t,loop.Runs s t (30*fs.length+1) s.size ∧ Finished s t acc marks leaf R := by
  induction fs generalizing s ptr acc n lo hi marks A R with
  | nil =>
    cases raw
    cases plan
    have stop : test.target s=some false := by simp [test,Comparison.target,old.nil_,flag_,flagWord]
    exact ⟨s,(Routine.while_done (reg:=0) (body:=body.code 0) stop).mono (by simp) le_rfl,
      ⟨_,_,_,old,.done⟩,⟨rfl,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  | cons f fs ih =>
    cases marks with
    | nil => cases plan
    | cons mark marks =>
      have non : ptr≠.nil := by cases raw;simp
      have go : test.target s=some true := by simp [test,Comparison.target,old.nil_,flag_,flagWord,non]
      obtain ⟨m,i,x,lo',hi',tail,B,R',exec,edit,free,rfl,raw',plan',next_,out,high⟩ :=
        turn s raw plan old
      let u := m.put 23 (flagWord tail)
      have begin_ : body.exec s=some u := by simp [body,Script.exec,exec,checked next_,u]
      have first := body.sound 0 begin_
      obtain ⟨t,finish,⟨head,l,r,last,back⟩,eff,pass⟩ := ih u raw' plan' next_.move rfl
      refine ⟨t,(Routine.while_step go first.1 finish).mono ?_ ?_,
        ⟨_,_,_,last,.cons ((eff.frame _ free).trans out) free back⟩,?_,?_⟩
      · change 27+2+(30*fs.length+1)≤_;rw [List.length_cons];omega
      · rw [first.2];simp
      · simpa using edit.next eff
      · intro j hj
        rw [pass j hj]
        simp only [u,Store.put,Function.update_of_ne (show j≠23 by omega),high j hj]

theorem run_runs (s : Mem) (raw : Raw s.heap ptr fs R)
    (plan : Plan addr slot fb tag (mask s.heap R) n lo hi fs marks leaf A)
    (old : State s ptr acc n lo hi) :
    ∃t,run.Runs s t (30*fs.length+4) s.size ∧ Finished s t acc marks leaf R := by
  let u := s.put 23 (flagWord ptr)
  obtain ⟨t,call,out,edit,pass⟩ := loop_runs u raw plan old.move rfl
  refine ⟨t,(Routine.seq_runs 0 (check.sound 0 (checked old)).1 call).mono ?_ (max_le le_rfl le_rfl),out,edit,?_⟩
  · change 2+1+(30*fs.length+1)≤_;omega
  · intro j hj
    rw [pass _ hj]
    exact Function.update_of_ne (show j≠23 by omega) _ _

end Walk

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch

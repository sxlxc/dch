module

public import DCH.Hull.ChartBucketRisePatchFollow
import Mathlib.Tactic

/-! Starting with the unmodified path of a real page search, reverse its
links and annotate the turns in place. The proof recovers the closing
loop's full precondition, including the writable footprint of each fork. -/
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


theorem Reverse.run_runs (s : Mem) (raw : Raw s.heap ptr fs R) (cursor : s.reg 21=ptr) :
    ∃t out,Reverse.run.Runs s t (16*fs.length+9) s.size ∧ Reverse.State t .nil out ∧
      Raw t.heap out fs.reverse R ∧ Effect s.heap t.heap R ∧ Reverse.Saved s t := by
  let u := (s.put 22 .nil).put 24 .nil
  let v := u.put 23 (flagWord ptr)
  have first : Reverse.init.exec s=some v := by
    by_cases zero : ptr=.nil <;>
      simp [Reverse.init,flag,Comparison.target,Script.exec,Atom.exec,Assignment.eval,
        Merger.Physical.BridgeCode.set,assign,flagWord,cursor,zero,ops,v,u,Store.put]
  obtain ⟨t,out,go,done_,rev,edit,high⟩ := Reverse.loop_runs v raw (.nil : Raw v.heap .nil ([] : List (Page.Frame α)) ∅)
    (Finset.disjoint_empty_right _) ⟨cursor,rfl,rfl,rfl⟩
  have call := Routine.seq_runs 0 (Reverse.init.sound 0 first).1 go
  refine ⟨t,out,call.mono ?_ (max_le le_rfl le_rfl),done_,by simpa using rev,edit,?_⟩
  · change 7+1+(16*fs.length+1)≤_;omega
  · intro j hj
    rw [high _ hj]
    simp [u,v,Store.put,show j≠22 by omega,show j≠24 by omega,show j≠23 by omega]

theorem Effect.same (edit : Effect h k A) : mask k A=mask h A := by
  apply Finmap.ext_lookup
  intro j
  rw [mask_lookup,mask_lookup]
  split
  · rfl
  · rw [edit.frame _ ‹j∉A›]

theorem Effect.together {z : Rows 4} (one : Effect h k A) (two : Effect k z A) : Effect h z A := by
  simpa using one.next two

theorem Terminal.mono (edge : Terminal addr slot fb tag h n A e) (keep : Kept h k) :
    Terminal addr slot fb tag k n A e := by
  obtain ⟨⟨d,l,rd⟩,off,bounds⟩ := edge
  exact ⟨⟨d,l,keep _ _ rd⟩,off,bounds.mono (hide keep _)⟩

theorem record (edge : Terminal addr slot fb tag (mask h R) leaf A e)
    (plan : Plan addr slot fb tag (mask (mask h R) {leaf}) root lo hi fs.reverse marks leaf A)
    (back : Back h .nil marks ptr R) :
    Trail addr slot fb tag (mask h {leaf}) leaf ptr fs A root := by
  obtain ⟨_,_,rd⟩ := edge.old
  have off : leaf∉R := by
    have mem := Finmap.mem_of_lookup_eq_some rd
    rw [←Finmap.mem_keys,mask_keys] at mem
    exact (Finset.mem_sdiff.mp mem).2
  have use : Back (mask h {leaf}) .nil marks ptr R := by
    apply back.move
    intro j hj
    have ne : j≠leaf := by rintro rfl;contradiction
    simp [mask_lookup,ne]
  have actual : mask (mask h {leaf}) (∅∪R)=mask (mask h R) {leaf} := by
    rw [Finset.empty_union,merge,merge,Finset.union_comm]
  rw [←actual] at plan
  have got := emerge plan use (Trail.done) (Finset.disjoint_empty_right _)
  simpa using got

def retrace := Routine.seq 0 Reverse.run Walk.run

theorem retrace_stable : RecordFields.Stable retrace := Reverse.stable.seq Walk.stable _

structure Entry (s : Mem) (root lo hi page : ℕ) (ptr : Word) : Prop where
  stack : s.reg 21=ptr
  node : s.reg 27=.ptr root
  low : s.reg 19=.ptr lo
  high : s.reg 20=.ptr hi
  page_ : s.reg 28=.ptr page

theorem retrace_runs (s : Mem)
    (raw : Raw s.heap ptr fs R)
    (edge : Terminal addr slot fb tag (mask s.heap R) leaf A e)
    (plan : Plan addr slot fb tag (mask (mask s.heap R) {leaf}) root lo hi fs.reverse marks leaf A)
    (input : Entry s root lo hi (addr e.data) ptr) :
    ∃t out,retrace.Runs s t (46*fs.length+14) s.size ∧
      Terminal addr slot fb tag t.heap leaf A e ∧
      Trail addr slot fb tag (mask t.heap {leaf}) leaf out fs A root ∧
      Effect s.heap t.heap R ∧ t.reg 27=.ptr leaf ∧ t.reg 21=out ∧ t.reg 22=.nil ∧
      ∀j : Fin 32,28 ≤ j.val → t.reg j=s.reg j := by
  obtain ⟨u,w,go,done,rev,edit,high⟩ := Reverse.run_runs s raw input.stack
  have large : Plan addr slot fb tag (mask u.heap R) root lo hi fs.reverse marks leaf A := by
    rw [edit.same];exact plan.mono trim
  have state : Walk.State u w .nil root lo hi :=
    ⟨done.prev,done.nil_,done.top,(high 27 (by decide)).trans input.node,
      (high 19 (by decide)).trans input.low,(high 20 (by decide)).trans input.high⟩
  obtain ⟨t,next_,⟨out,l,r,last,back⟩,effect,pass⟩ := Walk.run_runs u rev large state
  have change := edit.together effect
  have fresh : Terminal addr slot fb tag (mask t.heap R) leaf A e := by rw [change.same];exact edge
  have trail := record (fs:=fs) (root:=root) (lo:=lo) (hi:=hi) fresh
    (by rw [change.same];exact plan) back
  have size : u.size=s.size := congrArg Finset.card edit.shape
  refine ⟨t,out,(Routine.seq_runs 0 go next_).mono ?_ (max_le le_rfl size.le),fresh.mono trim,
    trail,change,last.node,last.prev,last.nil_,fun j hj => (pass _ hj).trans (high _ (by omega))⟩
  rw [List.length_reverse];omega

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch

module

public import DCH.Hull.ChartSlotGroveLinkLoop
import Mathlib.Tactic

/-! Use the observed count, header and interval endpoints on the physical patch return to populate all fresh owner links. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}

open Merger.Physical.BridgeCode (Script Atom ops)
variable {Y E F : List Merger.Physical.Cell}


namespace ReturnLinks
open Merger.Physical.SourceSplice (setField set_keys set_read Links nextAt nextAt_head links_append lastWord_head)
open Wire (marked Scanned marked_read)
open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9} {lo hi : Word}




theorem thread_bounds (cells : Thread H node (A++X++B)) :
    Links H 1 (ids X) (ptr (headAddr B)) ∧ ∀i∈ids X,Word.ptr i≠ptr (headAddr B) := by
  have all_ : Links H 1 ((node::ids A)++(ids X++ids B)) .nil := by
    simpa [ids] using cells.forward
  refine ⟨?_,?_⟩
  · simpa only [lastWord_head] using ((links_append ..).mp ((links_append ..).mp all_).2).1
  intro i hi
  have nd : ((node::ids A)++(ids X++ids B)).Nodup := by simpa [ids] using cells.unique
  have tail := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.2
  cases B with
  | nil => simp [ptr,headAddr]
  | cons y Y =>
    intro eq
    exact tail _ hi _ List.mem_cons_self (Word.ptr.inj eq)

theorem start (root_ : s.reg 4=.ptr root) (jump : Wire.word s.heap root 3=some (.ptr child))
    (low : s.reg 11=lo) (high : s.reg 0=hi) :
    ∃t,(initial.code 0).Runs s t 11 s.size ∧ t.heap=s.heap ∧ Fixed s t ∧
      Cursor t child root lo hi (s.reg 1) := by
  obtain ⟨z,lk,addr⟩ := Option.map_eq_some_iff.mp jump
  let a := (((s.put 2 hi).put 3 lo).put 5 (.ptr child)).put 6 (.scalar 1)
  have ev : (ops [.assignment (.copy 0 2),.assignment (.copy 11 3),.read 4 3 5,
      .assignment (.constant 1 6)]).exec s=some a := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,Store.put,high,low,root_,lk,addr,a]
  have call : initial.exec s=some (a.put 7 (flagWord hi (s.reg 1))) := by
    rw [initial,Script.exec,ev];exact flag_exec a
  refine ⟨_,(initial.sound 0 call).1,rfl,?_,rfl,rfl,rfl,rfl,root_,rfl,rfl⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem root_child (res : Resolved v w s u skipped)
    (done_ : Patched v w s u t X Y loc name A B E F K) :
    Wire.word t.heap v.root 3=some (.ptr v.child) := by
  have eq := (active_rows res v.root (List.mem_append_right _ List.mem_cons_self) 3).trans
    (show Wire.word s.heap v.root 3=some (.ptr v.child) from
      Option.map_eq_some_iff.mpr ⟨_,res.old.parent.data,rfl⟩)
  exact (done_.upper.same _ _ (by decide) (by decide) (by decide)
    (.inr (by decide)) (.inr (by decide))).trans
    ((done_.lower.same _ _ (by decide) (by decide) (by decide)
      (.inr (by decide)) (.inr (by decide))).trans eq)

theorem code_runs_keep (res : Resolved v w s u skipped)
    (done_ : Patched v w s u t X Y loc name A B E F K) :
    ∃c,code.Runs t c (15*X.length+13) t.size ∧ Fixed t c ∧ Scanned t.heap c.heap (X++Y) ∧
      Paired c.heap X Y v.child v.root ∧
      ∀i,i∉ids Y → Wire.word c.heap i 5=Wire.word t.heap i 5 := by
  obtain ⟨a,go,heap,fixed,arg⟩ := start done_.root (root_child res done_) done_.lowLeft done_.left
  rw [done_.right,←nextAt_head,←nextAt_head] at arg
  have ⟨left,_⟩ := thread_bounds done_.both.1.chain
  have ⟨right,stop⟩ := thread_bounds done_.both.2.chain
  have parts := done_.input.returned
  have nd : (ids (X++Y)).Nodup := by
    rw [ids,List.map_append,List.nodup_append]
    refine ⟨parts.low.chain.nodup,parts.high.chain.nodup,?_⟩
    intro i hi j hj eq
    exact parts.apart hi (eq.symm ▸ hj)
  obtain ⟨c,run,carry,fr,marked_,outside⟩ := walk_runs a arg (heap.symm ▸ left) (heap.symm ▸ right)
    stop nd (parts.low.order.trans parts.high.order.symm)
  rw [heap] at fr outside
  refine ⟨c,(Routine.seq_runs 0 go run).mono (by omega) (max_le le_rfl go.output_size),
    fixed.trans carry,fr,marked_,outside⟩

theorem code_runs (res : Resolved v w s u skipped)
    (done_ : Patched v w s u t X Y loc name A B E F K) :
    ∃c,code.Runs t c (15*X.length+13) t.size ∧ Fixed t c ∧ Scanned t.heap c.heap (X++Y) ∧
      Paired c.heap X Y v.child v.root := by
  obtain ⟨c,go,fix,fr,pair_,_⟩ := code_runs_keep res done_
  exact ⟨c,go,fix,fr,pair_⟩

open RecordFields

theorem growing : Growing code :=
  (script_effect true _ _).seq ((script_effect true _ _).loop _ _) _

end ReturnLinks
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove

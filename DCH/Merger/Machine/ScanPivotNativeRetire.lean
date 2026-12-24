module

public import DCH.Merger.Machine.ScanPivotNativeReceive
import Mathlib.Tactic

/-! Retire exactly one public handle and the removed source occurrence. A caller base can still be live in children and the parent, so the code keeps that row. The two source neighbors and two public links survive in registers. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}

def release (d : Bool) := Fragment.straight [
  .read 0 (SharedHandle.side d) 6,
  .read 6 8 7,.read 6 1 8,.read 0 1 4,.read 0 6 5,
  .release 6,.release 0,.clear 0,.clear 2]

def kept (h : Storage) (old : Cell) (handle : ℕ) := (h.erase old.addr).erase handle

theorem kept_more (h : Storage) (old : Cell) (handle : ℕ) (d : Bool) :
    Extends (Retire.kept h d handle old none) (kept h old handle) := by
  rw [Retire.kept_none]
  intro i row lk
  by_cases ca : i=handle
  · subst i;rw [Finmap.lookup_erase] at lk;contradiction
  by_cases cb : i=old.base
  · subst i;rw [Finmap.lookup_erase_ne ca,Finmap.lookup_erase] at lk;contradiction
  simpa only [kept,Finmap.lookup_erase_ne ca,Finmap.lookup_erase_ne cb] using lk

structure Saved (before : Memory) (old : Cell) (handle : ℕ) (after : Memory) : Prop where
  erased : after.heap=kept before.heap old handle
  handle_ : after.regs 0=.nil
  zero : after.regs 2=.nil
  dir : after.regs 9=before.regs 9
  previous : FingerTree.Code.read before.heap old.addr 8=some (after.regs 7)
  next : FingerTree.Code.read before.heap old.addr 1=some (after.regs 8)
  left : FingerTree.Code.read before.heap handle 1=some (after.regs 4)
  right : FingerTree.Code.read before.heap handle 6=some (after.regs 5)

theorem release_runs (d : Bool) {base handle : ℕ}
    (fields : Fields v.heap handle base (owners d old none))
    (arg : v.regs 0=.ptr handle) (shell : HasPayload v.heap old)
    (sep : handle≠old.addr) :
    ∃w,(release d).Runs v w 10 v.heap.keys.card ∧ Saved v old handle w := by
  obtain ⟨table,first,atSlot⟩ := fetch (fields.shell d)
  have slot : table (SharedHandle.side d)=.ptr old.addr := by
    cases d <;> exact atSlot
  obtain ⟨cell_,second,_⟩ := fetch shell.1
  let b := ((((v.set 6 (.ptr old.addr)).set 7 (cell_ 8)).set 8 (cell_ 1)).set 4 (table 1)).set 5 (table 6)
  let w := (({b with heap:=kept v.heap old handle} : Memory).set 0 .nil).set 2 .nil
  have live : handle∈(v.heap.erase old.addr).keys :=
    Finmap.mem_of_lookup_eq_some ((Finmap.lookup_erase_ne sep).trans first)
  have go : runOps v [.read 0 (SharedHandle.side d) 6,.read 6 8 7,.read 6 1 8,.read 0 1 4,
      .read 0 6 5,.release 6,.release 0,.clear 0,.clear 2] = some w := by
    have sh := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some second)
    have hh := Finmap.mem_keys.mp live
    simp [runOps,Op.apply,arg,first,second,slot,sh,hh,w,b,kept,Memory.set,Function.update]
  refine ⟨w,?_,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · simpa [release,Op.allocations] using Fragment.straight_run go
  all_goals simp [FingerTree.Code.read,first,second,w,b,Memory.set,Function.update]

end DCH.JoinDelete.Physical.ForkPath.Borrowed

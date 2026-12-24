module

public import DCH.Merger.Machine.ScanPivotNativeCall
import Mathlib.Tactic

/-! Save the splice guards in an arena. The erased heap is a logical view used by the ordinary retirement proof. The physical routine keeps both rows linked into the arena. -/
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
variable {w : Memory}
local notation "pivot" => locate es old.point

namespace ArenaEdit

def saveGuards (d : Bool) := Fragment.straight [
  .read 0 (SharedHandle.side d) 6,
  .read 6 8 7,.read 6 1 8,.read 0 1 4,.read 0 6 5,
  .clear 0,.clear 2]

theorem saveGuards_runs (d : Bool) {base handle : ℕ}
    (fields : Fields v.heap handle base (owners d old none))
    (arg : v.regs 0=.ptr handle) (shell : HasPayload v.heap old) :
    ∃w,(saveGuards d).Runs v ⟨w.regs,v.heap⟩ 8 v.heap.keys.card ∧ Saved v old handle w := by
  obtain ⟨table,first,atSlot⟩ := fetch (fields.shell d)
  have slot : table (SharedHandle.side d)=.ptr old.addr := by
    cases d <;> exact atSlot
  obtain ⟨cell_,second,_⟩ := fetch shell.1
  let b := ((((v.set 6 (.ptr old.addr)).set 7 (cell_ 8)).set 8 (cell_ 1)).set 4 (table 1)).set 5 (table 6)
  let w := (({b with heap:=kept v.heap old handle} : Memory).set 0 .nil).set 2 .nil
  have go : runOps v [.read 0 (SharedHandle.side d) 6,.read 6 8 7,.read 6 1 8,.read 0 1 4,
      .read 0 6 5,.clear 0,.clear 2] = some ⟨w.regs,v.heap⟩ := by
    simp [runOps,Op.apply,arg,first,second,slot,w,b,kept,Memory.set,Function.update]
  refine ⟨w,?_,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · simpa [saveGuards,Op.allocations] using Fragment.straight_run go
  all_goals simp [FingerTree.Code.read,first,second,w,b,Memory.set,Function.update]

theorem restored {i : ℕ} (ret : Saved v old i w) : Extends w.heap v.heap := by
  intro j row hit
  rw [ret.erased,kept] at hit
  by_cases h : j=i
  · rw [h,Finmap.lookup_erase] at hit;contradiction
  rw [Finmap.lookup_erase_ne h] at hit
  by_cases h : j=old.addr
  · rw [h,Finmap.lookup_erase] at hit;contradiction
  rwa [Finmap.lookup_erase_ne h] at hit

theorem suspend (st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt)
    (away : old.point∉I.side (!d))
    (privacy : ∀q∈xs,q.base∉[dir,l,r]) :
    ∃w,(saveGuards d).Runs v ⟨w.regs,v.heap⟩ 8 v.heap.keys.card ∧ Saved v old (pivot) w ∧
      Staged w st.model.next dir l r st.model.A' st.model.B' st.model.loc I.visible := by
  have none_ : Retained.opposite d A B old=none := by
    unfold Retained.opposite Partners.partner
    cases h : List.find? _ _ with
    | none => rfl
    | some y =>
      have mem : y∈cells (!d) A B := List.mem_of_find?_eq_some h
      have pt := of_decide_eq_true (List.find?_some (p:=fun q : Cell => decide (q.point=old.point)) h)
      have opp := st.model.input.ready.side_points (!d) ▸ List.mem_map_of_mem (f:=Cell.point) mem
      rw [pt] at opp
      exact (away opp).elim
  obtain ⟨_,fields⟩ := st.field_old
  rw [none_] at fields
  have mem := Retained.side_in st.was
  obtain ⟨w,run,ret⟩ := saveGuards_runs d fields st.splice.handle (st.original mem)
  have ext : Extends n.heap w.heap := by
    rw [st.heap,none_,ret.erased]
    exact kept_more _ _ _ _
  have stored := (st.staged privacy).extends ext
  have root := ret.dir.trans (st.splice.directory.trans st.model.run.directory)
  exact ⟨w,run,ret,stored.legal,⟨root,stored.roots.leftHeader,stored.roots.rightHeader,
    stored.roots.leftSource,stored.roots.rightSource⟩,stored.directory,stored.left,stored.right,stored.shells,
    stored.reserved,stored.unique,stored.separate,stored.privateHeaders,stored.refs,stored.survivors⟩

end ArenaEdit

end DCH.JoinDelete.Physical.ForkPath.Borrowed

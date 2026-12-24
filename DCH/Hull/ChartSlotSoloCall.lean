module

public import DCH.Hull.ChartSlotSoloPorts
import Mathlib.Tactic

/-! A six-field execution with saved rank and caller registers. The source-side test chooses one of the two actual programs, then returns the first packet for the next merger. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

open Merger.Physical.BridgeCode (ops)
variable {s : Descent.Machine} {d : JoinDelete.Physical.Directory} {slot node : ℕ}
  {m frame : Rows 6} {mate : ℕ → ℕ}

structure Restored (s t : Descent.Machine) : Prop where
  slot : t.reg 2=s.reg 3
  child : t.reg 3=s.reg 2
  parent : t.reg 4=s.reg 4
  saved : ∀i : Fin 37,i∈[5,8,10,11,12,13,14,33,34,35,36] → t.reg i=s.reg i

set_option maxRecDepth 4096 in
theorem call_runs (ready : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (old : q.Ready H) (entry : Entry q d H node slot)
    (arg : s.reg 3=.ptr slot) (top : s.reg 4=.ptr node) (dir : s.reg 9=.ptr q.dir) :
    let L := q.revealed
    ∃t k K next,(call q.right).Runs s t (245*L.length+357) (s.size+2*L.length) ∧
      Descent.Ready t K next k frame ∧ Lift.Kept H m mate K k next ∧ Lift.Closed K ∧
      Returned q d H K node (t.reg 0) ∧ Restored s t := by
  obtain ⟨init,initial,slot_,node_,directory⟩ := setup_runs ready closed old entry arg top dir
  obtain ⟨u,k,K,next,run,finish,keep,result,same⟩ := packed initial old entry slot_ node_ directory
  let x := Store.extra (R:=18) (K:=19) (putArgs s)
  let y := u.extend x
  have bank := (Lift.program (replace q.right)).bank_runs x run
  unfold small x at bank
  rw [Store.extend_base] at bank
  have ev : restore.exec y=some (putBack y) := rfl
  have full := Routine.seq_runs 0 init (Routine.seq_runs 0 bank (restore.sound 0 ev).1)
  have time : restore.cost=20 := rfl
  have size : y.size≤s.size+2*q.revealed.length := run.output_size
  dsimp only
  refine ⟨putBack y,k,K,next,full.mono (by omega) ?_,⟨finish.data.union,finish.data.disjoint,
    finish.data.heap,finish.data.release⟩,keep,finish.ready.1,result,same 2 (by decide),
    rfl,same 3 (by decide),?_⟩
  · change max s.size (max (s.size+2*q.revealed.length) y.size)≤_
    omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem select_runs (ready : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (old : q.Ready H) (entry : Entry q d H node slot)
    (arg : s.reg 3=.ptr slot) (top : s.reg 4=.ptr node) (dir : s.reg 9=.ptr q.dir)
    (pick : Descent.isLeft.target s=some (!q.right)) :
    let L := q.revealed
    ∃t k K next,select.Runs s t (245*L.length+358) (s.size+2*L.length) ∧
      Descent.Ready t K next k frame ∧ Lift.Kept H m mate K k next ∧ Lift.Closed K ∧
      Returned q d H K node (t.reg 0) ∧ Restored s t := by
  obtain ⟨t,k,K,next,run,rest⟩ := call_runs ready closed old entry arg top dir
  have side : (if !q.right then call false else call true).Runs s t
      (245*q.revealed.length+357) (s.size+2*q.revealed.length) := by
    cases h : q.right <;> rw [h] at run <;> exact run
  have go := Routine.branch_runs (P:=call false) (Q:=call true) pick side
  exact ⟨t,k,K,next,go.mono (by omega) (by omega),rest⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit

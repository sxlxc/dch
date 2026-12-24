module

public import DCH.Hull.ChartSlotSoloPacket
import Mathlib.Tactic

/-! Each newly exposed vertex takes 35 instructions and one allocation. The incoming and outgoing locator streams use opposite orders, so prepending produces the required left-to-right report. -/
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

open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}

theorem walk_runs (reserved : ∀i∈q.es.map Item.addr,i∈H.keys)
    (ready : Window q d H stop tail X Y)
    (ports : Ports s node (start Y tail) (start X stop) stop)
    (attached : ∀y∈Y,Belongs q H node y)
    (old : Marked q H s.heap ps) (acc : Built q d H s.heap node ps (s.reg 0)) :
    let result := (X.map Cell.point).reverse++ps
    ∃t,walk.Runs s t (35*X.length+1) (s.size+X.length) ∧ Saved s t ∧
      Marked q H t.heap result ∧ Built q d H t.heap node result (t.reg 0) := by
  induction ready generalizing s ps with
  | nil =>
    have stop_ : gate.target s=some false := by
      rw [gate,Comparison.target,ports.zero,ports.test]
      simp [start,nextAt,bit]
    exact ⟨s,Routine.while_done stop_,fun _ _ => rfl,old,acc⟩
  | @cons x y X Y pair ne rest ih =>
    have go : gate.target s=some true := by
      rw [gate,Comparison.target,ports.zero,ports.test]
      simp [start,nextAt,bit,ne]
    have step_ := (Window.cons pair ne rest).more old
    have here : Pair q d s.heap x y (start X stop) (start Y tail) := by
      cases step_ with
      | cons p _ _ => exact p
    obtain ⟨u,step,keep,first,heap,new⟩ := turn_runs ports here
    have change : Marked q H u.heap (x.point::ps) := by
      rw [heap];exact old.more (Marked.one here node (s.reg 0))
    have result : Built q d H u.heap node (x.point::ps) (u.reg 0) := by
      rw [first,heap];exact acc.add here (attached y List.mem_cons_self) old.live reserved
    obtain ⟨t,run,saved,marked,done_⟩ := ih new (fun z hz => attached z (.tail _ hz)) change result
    have full := Routine.while_step (reg:=0) go step run
    have cap := step.output_size
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,
      List.length_cons]
    exact ⟨t,full.mono (by omega) (by omega),keep.trans saved,marked,done_⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit

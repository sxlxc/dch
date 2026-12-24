module

public import DCH.Hull.ChartSlotSoloTopAdd
import Mathlib.Tactic

/-! The output walk consumes the newly installed lower interval right to left. Prepending both upper chains yields the ordered report and private source in forward order. -/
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

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

open Merger.Physical (Extends)
variable {zs : List Promotion}

structure Span (H : Rows 9) (X : List Cell) (stop : Word) : Prop where
  links : Links H 8 (X.map Cell.addr) stop
  data : ∀x∈X,HasPayload H x
  stop_ : ∀x∈X,Word.ptr x.addr≠stop

theorem walk_runs (src : Span H X stop)
    (arg : Ports s node dir (start X stop) stop) (old : Prepared H s.heap node dir zs)
    (active : s.reg 0=head (above zs)) (sources : s.reg 1=head (aside zs)) :
    ∃t,walk.Runs s t (54*X.length+1) (s.size+3*X.length) ∧ Saved s t ∧
      ∃ys,Prepared H t.heap node dir ys ∧ ys.map Promotion.child=X.reverse++zs.map Promotion.child ∧
        t.reg 0=head (above ys) ∧ t.reg 1=head (aside ys) := by
  induction X generalizing s zs with
  | nil =>
    have final_ : gate.target s=some false := by
      rw [gate,Comparison.target,arg.zero,arg.test]
      simp [start,nextAt,bit]
    exact ⟨s,Routine.while_done final_,fun _ _ => rfl,zs,old,rfl,active,sources⟩
  | cons x X ih =>
    have go : gate.target s=some true := by
      rw [gate,Comparison.target,arg.zero,arg.test]
      simp [start,nextAt,bit,src.stop_ x List.mem_cons_self]
    have data := src.data x List.mem_cons_self
    have rd {i f w} (h : FingerTree.Code.read H i f=some w) := Merger.Physical.SourceSplice.Extends.read old.more h
    obtain ⟨u,run,saved,front,top,heap,ports⟩ :=
      turn_runs (x:=x) arg (rd data.1) (rd src.links.1)
    let z := promoted s.heap x dir (s.reg 1)
    have step : Added s.heap u.heap node dir z (head (above zs)) (head (aside zs)) := by
      rw [heap,←active,←sources];exact added ..
    have base : Merger.Physical.Base s.heap z.child := by
      obtain ⟨r,hit,a,b⟩ := data.2
      exact ⟨_,old.more _ _ hit,a,b⟩
    have next := old.prepend step base
    have span : Span H X stop := ⟨src.links.2,fun _ h => src.data _ (.tail _ h),
      fun _ h => src.stop_ _ (.tail _ h)⟩
    obtain ⟨t,follow,hold,ys,done_,order,first,last⟩ := ih span ports next front top
    have all_ := Routine.while_step (reg:=0) go run follow
    have cap := run.output_size
    refine ⟨t,all_.mono (by rw [List.length_cons];omega) (by rw [List.length_cons];omega),
      fun i hi => (hold i hi).trans (saved i hi),ys,done_,?_,first,last⟩
    rw [order,List.reverse_cons,List.append_assoc];rfl

theorem growing : RecordFields.Growing walk := by
  have header_ : RecordFields.Growing header :=
    Lift.checked_alloc.seq ((RecordFields.script_effect true _ _).seq
      (Lift.checked_alloc.seq (RecordFields.script_effect true _ _) _) _) _
  have turn_ : RecordFields.Growing turn :=
    (RecordFields.script_effect true _ _).seq (header_.seq (Lift.checked_alloc.seq
      ((RecordFields.script_effect true _ _).seq (RecordFields.script_effect true _ _) _) _) _) _
  exact turn_.loop _ _

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit

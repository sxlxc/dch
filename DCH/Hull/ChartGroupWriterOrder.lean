module

public import DCH.Hull.ChartGroupWriterFlip
import Mathlib.Tactic

/-! Restore the exact order of the functional report sequence using one new header per chunk. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

open Buckets.PairPage (mask mask_keep)
variable {A : Finset ℕ}
variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

variable {α : Type} {L : Rows 6 → Word → List α → Prop} {rs ts : List α}

theorem flipLoop_runs (spec : Headers A L) (s : Machine) (room : Buffer A s.base m frame)
    (go : again.target s=some (decide (s.reg 19≠.nil)))
    (read_ : L m (s.reg 19) rs) (out : L m (s.reg 16) ts) :
    ∃t k,flipLoop.Runs s t (37*rs.length+1) (s.size+rs.length) ∧ Buffer A t.base k frame ∧
      Preserves m k ∧ L k (t.reg 16) (rs.reverse++ts) := by
  induction rs generalizing m s ts with
  | nil =>
    have done_ : again.target s=some false := by
      rw [go,show s.reg 19=.nil from spec.nil.mp read_];rfl
    exact ⟨s,m,Routine.while_done done_,room,fun _ _ hit => hit,out⟩
  | cons r rs ih =>
    have yes : again.target s=some true := by
      obtain ⟨_,_,ptr,_⟩ := spec.cons.mp read_
      rw [go,ptr];rfl
    obtain ⟨u,y,step_,mid,ext,guard_,tail,data⟩ := flipOne_runs spec s room read_ out
    obtain ⟨t,k,rest,finish,more,final_⟩ := ih u mid guard_ tail data
    have both := Routine.while_step (reg:=0) yes step_ rest
    have := step_.output_size
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨_,_,both.mono (by omega) (by omega),finish,preserve ext more,final_⟩

def invertArgs : Script20 :=
  .seq (ops [.assignment (.copy 16 19),.assignment (.clear 16)]) checkMore
def invert : Routine20 := .seq 0 (invertArgs.code 0) flipLoop

theorem invert_list (spec : Headers A L) (s : Machine) (room : Buffer A s.base m frame)
    (read_ : L m (s.reg 16) rs.reverse) :
    ∃t k,invert.Runs s t (37*rs.length+11) (s.size+rs.length) ∧
      Buffer A t.base k frame ∧ Preserves m k ∧ L k (t.reg 16) rs := by
  let u := (s.put 19 (s.reg 16)).put 16 .nil
  have ev : invertArgs.exec s=some (markedMore u) := by
    simp [invertArgs,ops,Script.exec,Atom.exec,Assignment.eval,checkMore_exec,u]
  obtain ⟨t,k,loop,done_,more,out⟩ := flipLoop_runs (ts:=[]) spec (markedMore u)
    ⟨room.heap,room.apart,room.release,room.live⟩ (again_test u) read_ (spec.nil.mpr rfl)
  rw [List.length_reverse] at loop
  rw [List.reverse_reverse,List.append_nil] at out
  have both := Routine.seq_runs 0 (invertArgs.sound 0 ev).1 loop
  exact ⟨_,_,both.mono (by rw [show invertArgs.cost=9 from rfl];omega)
    (max_le (Nat.le_add_right ..) le_rfl),done_,more,out⟩

open Buckets.Stream (Input)

def reportHeaders (c : Config) (fb : Row) : Headers A (fun m => Input c (mask m A) fb c.tag) where
  body := fun m w a b r => PairAt (mask m A) fb c.tag a b (Key.named c.tag r.lo) (Key.named c.tag r.hi) ∧
    Buckets.Packet.ArcStack c (mask m A) fb c.tag w r.arcs.reverse
  nil := Iff.rfl
  cons := by intros;rw [Input];simp only [and_assoc]
  stable := fun q ext => ⟨Buckets.Payload.pair_mono q.1 (restrict A ext),arcs_more q.2 ext⟩
  more := input_more

theorem invert_runs (s : Machine) (room : Buffer A s.base m frame)
    {reports : List Sentinels.Symbolic.Report}
    (read_ : Input c (mask m A) fb c.tag (s.reg 16) reports.reverse) :
    ∃t k,invert.Runs s t (37*reports.length+11) (s.size+reports.length) ∧
      Buffer A t.base k frame ∧ Preserves m k ∧ Input c (mask k A) fb c.tag (t.reg 16) reports :=
  invert_list (reportHeaders c fb) s room read_

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer

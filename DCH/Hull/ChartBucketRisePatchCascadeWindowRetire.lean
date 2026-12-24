module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowMaterialize
import Mathlib.Tactic

/-! Build the retirement stack for exactly the affected chunks, preserving the suffix and cursor. -/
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
open Buckets.Stream (Input)
namespace Window
variable {A : Finset ℕ} {m k frame : Rows 6} {c : Config} {fb : Row} {p : Point}
  {ps xs ys tail_ : List Point} {prev : Option Point} {h : ℕ}
  {cs : List (List Point)} {rs : List Sentinels.Symbolic.Report}

open Buckets.Packet (LineStack)
variable {ids : List ℕ}

def countdown : Slot.Primary.Text :=
  ops [.assignment (.constant 1 6),.assignment (.arithmetic .sub 14 6 14)]
def tick (s : Work) (n : ℕ) := (s.put 6 (.scalar 1)).put 14 (.scalar n)
def another : Comparison 16 := .less 13 14
def pop : Program := .seq 0 line (countdown.code 0)
def collect : Program := .repeatWhile another 0 pop
def begin_ : Slot.Primary.Text := ops [.assignment (.constant 0 13),.assignment (.clear 0)]
def retire : Program := .seq 0 (begin_.code 0) collect
def Keeps (s t : Work) :=
  ∀i : Reg,8 ≤ i.val → i.val < 13 → i ≠ 11 → t.reg i=s.reg i

theorem countdown_runs (s : Work) (n : ℕ) (count : s.reg 14=.scalar (n+1 : ℕ)) :
    (countdown.code 0).Runs s (tick s n) 4 s.size := by
  have ev : countdown.exec s=some (tick s n) := by
    simp [countdown,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,tick,count]
  exact (countdown.sound 0 ev).1

theorem collect_runs (s : Work) (room : Buffer A s m frame) (zero : s.reg 13=.scalar 0)
    (src : PointsOn A c m (s.reg 5) (ps++tail_)) (count : s.reg 14=.scalar ps.length)
    (old : LineStack c (mask m A) (s.reg 0) ids) :
    ∃t k,collect.Runs s t (40*ps.length+1) (s.size+ps.length) ∧
      Buffer A t k frame ∧ Preserves m k ∧ Keeps s t ∧
      PointsOn A c k (t.reg 5) tail_ ∧
      LineStack c (mask k A) (t.reg 0) ((ps.map c.tag).reverse++ids) := by
  induction ps generalizing s m ids with
  | nil =>
    have test : another.target s=some false := by simp [another,Comparison.target,count,zero]
    exact ⟨s,m,Routine.while_done test,room,fun _ _ e => e,fun _ _ _ _ => rfl,src,old⟩
  | cons p ps ih =>
    have test : another.target s=some true := by simp [another,Comparison.target,count,zero];positivity
    rw [List.cons_append] at src
    obtain ⟨u,y,run,mid,ext,held,_,rest,stack⟩ := line_runs s room src old
    have clock := countdown_runs u ps.length ((held 14 (by decide) (by decide) (by decide)).trans count)
    let v := tick u ps.length
    have seen : v.reg 13=.scalar 0 :=
      (held 13 (by decide) (by decide) (by decide)).trans zero
    obtain ⟨t,k,loop,out,more,keep,done_,payload⟩ :=
      ih v ⟨mid.heap,mid.apart,mid.release,mid.live⟩ seen rest (by simp [v,tick,Store.put]) stack
    have full := Routine.while_step (reg:=0) test (Routine.seq_runs 0 run clock) loop
    have size := run.output_size
    have eq : v.size=u.size := rfl
    have eq' : (tick u ps.length).size=u.size := rfl
    simp only [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ⟨t,k,full.mono (by omega) (by omega),out,preserve ext more,?_,done_,payload⟩
    intro i lo hi ne
    rw [keep i lo hi ne]
    have off : i≠14 := by intro e;subst i;revert hi;decide
    have away : i≠6 := by intro e;subst i;revert lo;decide
    simp only [v,tick,Store.put,Function.update_of_ne off,Function.update_of_ne away]
    exact held i lo (by omega) ne

theorem retire_runs (s : Work) (room : Buffer A s m frame)
    (src : PointsOn A c m (s.reg 5) (ps++tail_)) (count : s.reg 14=.scalar ps.length) :
    ∃t k,retire.Runs s t (40*ps.length+6) (s.size+ps.length) ∧
      Buffer A t k frame ∧ Preserves m k ∧ Keeps s t ∧
      PointsOn A c k (t.reg 5) tail_ ∧
      LineStack c (mask k A) (t.reg 0) (ps.map c.tag).reverse := by
  let u := (s.put 13 (.scalar 0)).put 0 .nil
  have ev : begin_.exec s=some u := by simp [begin_,ops,Script.exec,Atom.exec,Assignment.eval,u,Store.put]
  obtain ⟨t,k,run,out,ext,keep,rest,data⟩ :=
    collect_runs (ids:=[]) u ⟨room.heap,room.apart,room.release,room.live⟩ rfl src count rfl
  have full := Routine.seq_runs 0 (begin_.sound 0 ev).1 run
  rw [List.append_nil] at data
  refine ⟨t,k,full.mono (by rw [show begin_.cost=4 from rfl];omega)
    (max_le (Nat.le_add_right ..) le_rfl),out,ext,?_,rest,data⟩
  intro i lo hi ne
  rw [keep i lo hi ne]
  have off : i≠13 := by intro e;subst i;revert hi;decide
  have away : i≠0 := by intro e;subst i;revert lo;decide
  simp only [u,Store.put,Function.update_of_ne off,Function.update_of_ne away]

end Window
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer

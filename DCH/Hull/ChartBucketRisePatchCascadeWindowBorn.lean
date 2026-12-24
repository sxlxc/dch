module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowLoop
import Mathlib.Tactic

/-! Bound all writes, inversions, and traversals by the number of changed points. -/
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

def reports (prev : Option Point) (tail_ : List Point) (h : ℕ) (xs : List Point) :=
  (Sentinels.Symbolic.describe prev tail_.head? (packList h xs)).ret

theorem report_count (prev : Option Point) (tail_ : List Point) (h : ℕ) (pos : 0<h) (xs : List Point) : (reports prev tail_ h xs).length≤xs.length := by
  have claim (cs : List (List Point)) (prev : Option Point) :
      (Sentinels.Symbolic.describe prev tail_.head? cs).ret.length≤cs.flatten.length := by
    induction cs generalizing prev with
    | nil => exact le_rfl
    | cons x cs ih =>
      cases x with
      | nil =>
        simp only [Sentinels.Symbolic.describe,List.flatten_cons,List.nil_append]
        exact ih prev
      | cons p ps =>
        have := ih (some ((p::ps).getLastD p))
        simp only [Sentinels.Symbolic.describe,List.flatten_cons,List.length_append,List.length_cons]
        omega
  exact (claim (packList h xs) prev).trans (congrArg List.length (packList_spec h pos xs).1).le

theorem buildReports_runs (s : Machine) (room : Buffer A s.base m frame)
    (src : PointsOn A c m (s.reg 5) (ps++tail_)) (lt : Increasing (ps++tail_)) (pos : 0<h)
    (bottom_ : Boundary c (mask m A) fb (s.reg 10) .bottom) (top_ : Boundary c (mask m A) fb (s.reg 11) (divider prev (ps++tail_).head?))
    (unit : s.reg 17=.scalar h) (count : s.reg 18=.scalar ps.length) :
    ∃t k,buildReports.Runs s t (152*ps.length+6) (s.size+4*ps.length) ∧
      Buffer A t.base k frame ∧ Preserves m k ∧ Input c (mask k A) fb c.tag (t.reg 16) (reports prev tail_ h ps).reverse := by
  let u := (s.put 6 (.scalar 0)).put 16 .nil
  have ev : loadCount.exec s=some u := by
    simp [loadCount,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,u]
  let cs := packList h ps
  obtain ⟨flat,valid⟩ := packList_spec h pos ps
  have ent : Listing tail_ A c m fb prev cs.flatten [] h u := by
    rw [show cs.flatten=ps from flat]
    exact ⟨src,rfl,bottom_,top_,rfl,unit,count⟩
  obtain ⟨t,k,loop,out,ext,data⟩ := chunks_runs cs ⟨valid,layout h pos ps⟩
    (by rw [show cs.flatten=ps from flat];exact lt) u ⟨room.heap,room.apart,room.release,room.live⟩ ent
  rw [show cs.flatten=ps from flat] at loop
  rw [List.append_nil] at data
  have both := Routine.seq_runs 0 (loadCount.sound 0 ev).1 loop
  exact ⟨t,k,both.mono (by rw [show loadCount.cost=4 from rfl];omega)
    (max_le (Nat.le_add_right ..) le_rfl),out,ext,data⟩

theorem born_runs (s : Machine) (room : Buffer A s.base m frame)
    (src : PointsOn A c m (s.reg 5) (ps++tail_)) (lt : Increasing (ps++tail_)) (pos : 0<h)
    (bottom_ : Boundary c (mask m A) fb (s.reg 10) .bottom) (top_ : Boundary c (mask m A) fb (s.reg 11) (divider prev (ps++tail_).head?))
    (unit : s.reg 17=.scalar h) (count : s.reg 18=.scalar ps.length) :
    ∃t k,born.Runs s t (189*ps.length+18) (s.size+5*ps.length) ∧
      Buffer A t.base k frame ∧ Preserves m k ∧ Input c (mask k A) fb c.tag (t.reg 16) (reports prev tail_ h ps) := by
  obtain ⟨u,y,loop,mid,ext,tmp⟩ := buildReports_runs s room src lt pos bottom_ top_ unit count
  obtain ⟨t,k,run,done_,more,data⟩ := invert_runs u mid tmp
  have both := Routine.seq_runs 0 loop run
  have := loop.output_size
  have := report_count prev tail_ h pos ps
  exact ⟨_,_,both.mono (by omega) (by omega),done_,preserve ext more,data⟩

end Window
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer

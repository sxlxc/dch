module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowMany
import Mathlib.Tactic

/-! Read the report and arc stacks produced by the symbolic writer directly. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

private theorem arc_points (l r : Option Point) (ps : List Point) :
    ((Sentinels.Symbolic.arcStream l r ps).ret.map Sentinels.Symbolic.Arc.point)=ps := by
  induction ps generalizing l with
  | nil => rfl
  | cons x xs ih =>
    simp only [Sentinels.Symbolic.arcStream,List.map_cons,ih]

theorem of_arcs {arcs : List Sentinels.Symbolic.Arc} {rows : Rows 6}
    (in_ : Buckets.Packet.ArcStack c rows fb c.tag head_ arcs)
    (read : Preserves rows w) :
    Stack c w head_ (arcs.map Sentinels.Symbolic.Arc.point) := by
  induction arcs generalizing head_ with
  | nil => exact in_
  | cons a as ih =>
    obtain ⟨i,row,ptr,rd,_,line,_,tail⟩ := in_
    exact ⟨i,row,ptr,read _ _ rd,line,ih tail⟩

theorem of_reports {rows : Rows 6} {l r : Option Point}
    (in_ : Buckets.Stream.Input c rows fb c.tag head_ (buildSymbolic l r pieces_).ret)
    (read : Preserves rows w) : Reports c w head_ pieces_ := by
  change Buckets.Stream.Input c rows fb c.tag head_
    (Sentinels.Symbolic.describe l r (pieces_.map Piece.points)).ret at in_
  induction pieces_ generalizing head_ l with
  | nil => exact in_
  | cons a as ih =>
    simp only [List.map_cons,Piece.points,Sentinels.Symbolic.describe] at in_
    obtain ⟨i,row,ptr,rd,_,src,rest⟩ := in_
    have old := of_arcs src read
    rw [List.map_reverse,arc_points] at old
    exact ⟨_,_,ptr,read _ _ rd,old,ih rest⟩

def begin_ : Note := .seq (assign (.clear 3)) flag
def decorate : Code37 := .seq 0 (begin_.code 0) write

theorem decorate_runs {rows : Rows 6} {l r : Option Point}
    (ok : Layout book w frame s)
    (reports : Buckets.Stream.Input c rows fb c.tag (s.reg 0) (buildSymbolic l r pieces_).ret)
    (read : Preserves rows w)
    (live : ∀p∈pieces_.flatMap Piece.points,Origin c g frame p ∧ g p∈book)
    (uniq : ((pieces_.flatMap Piece.points).map g).Nodup) :
    ∃t k,decorate.Runs s t (35*lineCount pieces_+6) s.size ∧
      Layout k w frame t ∧ Change book k ((pieces_.flatMap Piece.points).map g) ∧
      (∀piece∈pieces_,Labelled g k piece) ∧ saved s t := by
  let u := s.put 3 .nil
  obtain ⟨test_,guard_⟩ := marked_exec u rfl
  have ev : begin_.exec s=some (marked u) := by
    rw [begin_,Script.exec];exact test_
  obtain ⟨t,k,loop,out,change_,labels,held⟩ :=
    write_runs (s:=marked u) ⟨ok.heap,ok.apart,ok.dis⟩ guard_ (of_reports reports read) live uniq
  have full := Routine.seq_runs 0 (begin_.sound 0 ev).1 loop
  have bound : pieces_.length≤lineCount pieces_ := count_le_points _
  refine ⟨t,k,full.mono (by rw [show begin_.cost=4 from rfl];omega)
    (max_le le_rfl le_rfl),out,change_,labels,?_⟩
  intro i lo ne
  have diff (a : Fin 37) (lt : a.val<5) : i≠a := fun e => Nat.not_lt_of_ge lo (e.symm ▸ lt)
  rw [held _ lo ne]
  simp [u,marked,Store.put,Function.update_of_ne (diff 2 (by decide)),Function.update_of_ne (diff 3 (by decide))]

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner

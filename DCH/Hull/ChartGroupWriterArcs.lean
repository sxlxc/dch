module

public import DCH.Hull.ChartGroupWriterStep
import Mathlib.Tactic

/-! Run the exact arc stream for a chunk, with the next point of the next chunk as the right neighbor. -/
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

open Sentinels.Symbolic (Leaf Arc Report edge upper lower)
open Buckets.Packet (ArcStack)
variable {prev : Option Point} {n : ℕ} {arcs : List Sentinels.Symbolic.Arc}


theorem emitArcs_runs (xs ys : List Point) (s : Work) (room : Buffer A s m frame)
    (lt : Increasing (xs++ys)) (cur : Cursor A c m fb prev (xs++ys) arcs xs.length s) :
    let new_ := (Sentinels.Symbolic.arcStream prev ys.head? xs).ret
    ∃t k,emitArcs.Runs s t (108*xs.length+1) (s.size+3*xs.length) ∧
      Buffer A t k frame ∧ Preserves m k ∧
      Cursor A c k fb (afterPoint prev xs) ys (new_.reverse++arcs) 0 t := by
  induction xs generalizing m s prev arcs with
  | nil => exact ⟨s,m,Routine.while_done cur.test,room,fun _ _ hit => hit,cur⟩
  | cons p xs ih =>
    have yes : pending.target s=some true := by rw [cur.test];simp
    rw [List.cons_append,List.length_cons] at cur
    rw [List.cons_append] at lt
    obtain ⟨u,y,run,mid,ext,at_⟩ := step_runs s room lt cur
    obtain ⟨t,k,loop,out,more,data⟩ := ih u mid (List.pairwise_cons.mp lt).2 at_
    have full := Routine.while_step (reg:=0) yes run loop
    have := run.output_size
    rw [next_point] at data
    simp only [Sentinels.Symbolic.arcStream,List.length_cons,after_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append]
    exact ⟨_,_,full.mono (by omega) (by omega),out,preserve ext more,data⟩

theorem after_getLast (prev : Option Point) (p : Point) (xs : List Point) :
    afterPoint prev (p::xs)=some ((p::xs).getLastD p) := by
  rw [afterPoint,List.getLast?_eq_some_getLast (List.cons_ne_nil p xs)];rfl

theorem divider_last (prev : Option Point) (p : Point) (xs ys : List Point) :
    divider (afterPoint prev (p::xs)) ys.head? =
      Sentinels.Symbolic.lower ((p::xs).getLastD p) ys.head? := by
  rw [after_getLast];rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer

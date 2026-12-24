module

public import DCH.Hull.ChartGroupNativeSweep
import Mathlib.Tactic

/-! One fixed native routine executes the prepared group and sweeps
its temporary records. The pre-queue heap is preserved pointwise. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

def finish : Code := .seq 11 perform cleanup
def build : Code := .seq 11 ((RecordFields.routine Group.prepare 3).bank 7) finish

abbrev lift (s : Group.Wide) (e : RecordFields.Extra 3) (saved : Fin 7 → Word) : Work :=
  (RecordFields.store e s).extend saved

theorem lift_size (s : Group.Wide) (e : RecordFields.Extra 3) (saved : Fin 7 → Word) :
    (lift s e saved).size=s.size := by
  change (RecordFields.heap e s.heap).keys.card=_
  rw [RecordFields.keys];rfl

theorem finish_runs (hs : Merger.Spec op rep φ C) (u : Group.Wide) (saved : Fin 7 → Word)
    (job : Job m u.base xs zs root b)
    (old : List.Forall₂ (Resident d (RecordFields.heap e m)) (xs.map Cell.value) bs)
    {n : ℕ} (order : Evaluate (BlockState.primary hs) xs bs zs root out n) :
    ∃t,finish.Runs (lift u e saved) t (134*n+8*zs.length+31) (u.size+3*n) ∧
      Extends (RecordFields.heap e m) t.heap ∧ Present out ∧
      Nonempty (Root d t.heap out.lines (t.reg 13)) := by
  let s := lift u e saved
  obtain ⟨v,exec_,head,changed,present,⟨q⟩⟩ :=
    perform_runs hs s order (ofJob job old) job.result job.next
      (last_link job.order job.buffer.line)
  have scratch := scratch_of job.buffer.line job.buffer.hole (e:=e) changed

  have ptr : v.reg 19=Arena.front ((xs++zs).map Cell.addr++[b]) .nil := by
    rw [head,Arena.front_append]
    exact job.begin_
  obtain ⟨t,free,heap,after_⟩ :=
    cleanup_runs v (out:=out) job.buffer.fresh scratch ptr q
  have full := Routine.seq_runs 11 exec_ free
  have size : s.size=u.size := lift_size u e saved
  refine ⟨t,full.mono ?_ ?_,?_,present,after_⟩
  · rw [List.length_append,List.length_map,List.length_append,←job.count,
      List.length_singleton];omega
  · have := exec_.output_size;omega
  · rw [heap]
    exact restored job.buffer changed

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native

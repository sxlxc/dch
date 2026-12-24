module

public import DCH.Hull.ChartGroupNativeFinish
import Mathlib.Tactic

/-! Execute all joins of one full rank from the supplied header.
The only data hypotheses are the incoming and stored counted roots
in a common directory. Both creations per pair are instruction runs. -/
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

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

theorem resident_inputs (roots : Route h → Slot.Payload)
    (source : Live d H p seed)
    (old : ∀r∈rs,Live d H (roots r) (cache.get r)) :
    List.Forall₂ (Resident d H) (leaves p roots rs) (seed::rs.map cache.get) := by
  refine .cons ⟨_,rfl,source⟩ ?_
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    exact .cons ⟨_,rfl,old r (.head _)⟩ (ih (fun _ mem => old _ (.tail _ mem)))

theorem build_runs (hs : Merger.Spec op rep φ C) (s : Group.Wide)
    (saved : Fin 7 → Word) (support : RecordFields.Supported e s.heap)
    (step : Visit hs m tab cache j a ids seed event rs)
    (ptr : s.reg 12=.ptr a) (frame : Rows 6) (eq : s.heap=m ∪ frame)
    (source : Live d (RecordFields.heap e s.heap) (payload s.base) seed)
    (old : ∀r∈rs,Live d (RecordFields.heap e s.heap) (content m tab r) (cache.get r)) :
    let cost := (group (BlockState.primary hs) event.inputs).time
    ∃t,build.Runs (lift s e saved) t (210*cost) (s.size+2*2^j+3*cost) ∧
      Extends (RecordFields.heap e s.heap) t.heap ∧ Present event.output ∧
      Nonempty (Root d t.heap event.output.lines (t.reg 13)) := by

  obtain ⟨v,b,xs,zs,root,time,prep,_,job,data,order,pay,_⟩ := step.run s ptr eq
  have args : List.Forall₂ (Resident d (RecordFields.heap e s.heap))
      (xs.map Cell.value) event.inputs := by
    rw [data,step.inputs]
    exact resident_inputs _ source old
  obtain ⟨t,finish_,ext,live,result⟩ := finish_runs hs v saved job args order
  have enter_ := (RecordFields.routine Group.prepare 3).bank_runs saved (growing.runs e support prep)
  have full := Routine.seq_runs 11 enter_ finish_
  refine ⟨t,full.mono ?_ ?_,ext,live,result⟩
  · have bound := order.bound
    unfold charge at pay
    omega
  · have := prep.output_size;omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native

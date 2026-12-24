module

public import DCH.Hull.ChartSlotGroveFinish
public import DCH.Hull.ChartSlotDelayedBuild
import Mathlib.Tactic

/-! Reconstruct the whole promoted block at the original group bound, including setup and the final sweep. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Lift Lift.Delayed Kinetic.Tournament
variable {m : Rows 6} {h a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {stop_ : Word} {events : List (Outer.Birth rep)} {js : List ℕ} {s : Registers}
open Arena (front)

def StoredAt (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ) (d : JoinDelete.Physical.Directory)
    (H : Rows 9) (p : Slot.Payload) (l : Block rep) := Rooted hs ranks d H p.block l

theorem StoredAt.more {q : Slot.Payload} (old : StoredAt hs ranks d H q l) (more : Extends H J) :
    StoredAt hs ranks d J q l := Rooted.more old more

theorem resident_inputs (hs : Merger.Spec op rep φ C) {p : Slot.Payload} (roots : Route h → Slot.Payload)
    (source : StoredAt hs ranks d H p seed)
    (old : ∀r∈rs,StoredAt hs ranks d H (roots r) (cache.get r)) :
    List.Forall₂ (LeafAt hs ranks d H) (leaves p roots rs) (seed::rs.map cache.get) := by
  refine .cons ⟨_,rfl,source⟩ ?_
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    exact .cons ⟨_,rfl,old r (.head _)⟩ (ih (fun _ mem => old _ (.tail _ mem)))

theorem build_runs (hs : Merger.Spec op rep φ C) (s : Group.Wide)
    (saved : Fin 7 → Word) {e : RecordFields.Extra 3} (support : RecordFields.Supported e s.heap)
    (step : Visit hs s.heap tab cache j a ids seed event rs) (same : Lift.Balance.EvenInputs event) (ptr : s.reg 12=.ptr a)
    (source : StoredAt hs ranks d (RecordFields.heap e s.heap) (payload s.base) seed)
    (old : ∀r∈rs,StoredAt hs ranks d (RecordFields.heap e s.heap) (content s.heap tab r) (cache.get r)) :
    let cost := (group (BlockState.primary hs) event.inputs).time
    ∃t y,(defer build).Runs (lift s e saved) t (210*cost) (s.size+2*2^j+3*cost) ∧
      build.Runs (lift s e saved) y (210*cost) (s.size+2*2^j+3*cost) ∧
      Extends y.heap t.heap ∧ Extends (RecordFields.heap e s.heap) t.heap ∧
      Rooted hs ranks d t.heap (t.reg 13) event.output := by
  obtain ⟨v,b,xs,zs,root,time,prep,_,job,data,order,pay,_⟩ := step.run s ptr (frame:=∅) (by simp)
  have args : List.Forall₂ (LeafAt hs ranks d (RecordFields.heap e s.heap))
      (xs.map Cell.value) event.inputs := by
    rw [data,step.inputs]
    exact Grove.resident_inputs hs _ source old
  obtain ⟨t,y,delay,finish_,ext,kept,result⟩ := Grove.finish_runs hs v saved job args order
    (Lift.Balance.initial same step.full)
  have enter_ := (RecordFields.routine Group.prepare 3).bank_runs saved (growing.runs e support prep)
  rw [build,defer_seq,defer_eq checked_queue]
  have bound := order.bound
  unfold charge at pay
  have := prep.output_size
  refine ⟨t,y,(Routine.seq_runs 11 enter_ delay).mono ?_ ?_,
    (Routine.seq_runs 11 enter_ finish_).mono ?_ ?_,kept,ext,result⟩ <;> omega

theorem on_heap (hs : Merger.Spec op rep φ C) (s : Group.Native.Work)
    (step : Visit hs m tab cache j a ids seed event rs) (same : Lift.Balance.EvenInputs event) (old : Over m s.heap)
    (ptr : s.reg 12=.ptr a) (source : StoredAt hs ranks d s.heap (input s) seed)
    (entries : ∀r∈rs,StoredAt hs ranks d s.heap (content m tab r) (cache.get r)) :
    let cost := (group (BlockState.primary hs) event.inputs).time
    ∃t y,(defer build).Runs s t (210*cost) (s.size+2*2^j+3*cost) ∧
      build.Runs s y (210*cost) (s.size+2*2^j+3*cost) ∧
      Extends y.heap t.heap ∧ Extends s.heap t.heap ∧ Rooted hs ranks d t.heap (t.reg 13) event.output := by
  obtain ⟨visit_,content_eq⟩ := project_visit step old
  have call := Grove.build_runs (d:=d) (ranks:=ranks) hs (Group.Native.narrow s) (tailRegs s) (Group.Native.support s.heap) visit_ same
  have eq : RecordFields.heap (Group.Native.extra s.heap) (Group.Native.narrow s).heap=s.heap := recover _
  have size : (Group.Native.narrow s).size=s.size := congrArg Finset.card (project_keys _)
  rw [eq,recover_work,size] at call
  refine call ptr source ?_
  intro r hr
  change StoredAt hs ranks d s.heap (content (Group.Native.project s.heap) tab r) (cache.get r)
  rw [content_eq _ hr];exact entries r hr


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove

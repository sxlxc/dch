module

public import DCH.Hull.ChartSlotDelayedPromote
import Mathlib.Tactic

/-! The loop now uses delayed queue reclamation at each rank.
Its charge includes the cells retained at the preceding ranks. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Delayed
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}


variable {stop_ : Word} {out : Block rep} {events : List (Outer.Birth rep)} {js : List ℕ}
open Arena (front)

theorem cascade_runs (hs : Merger.Spec op rep φ C) (s : Registers)
    (st : Group.Stages hs m tab cache j ids seed events out js rs)
    (unique : ids.Nodup) (old : Over m s.heap) (ports : Group.Native.At s ids (front js .nil))
    (source : PointsTo d s.heap (s.reg 4) seed)
    (entries : ∀r∈rs,Group.Native.Live d s.heap (content m tab r) (cache.get r)) :
    let n := (events.map (charge hs)).sum
    ∃t,(defer cascade).Runs s t (210*n+1) (s.size+3*n) ∧ Extends s.heap t.heap ∧
      Group.Native.At t js (front js .nil) ∧ PointsTo d t.heap (t.reg 4) out ∧
      Reports hs d t.heap (s.reg 23) events (t.reg 23) := by
  rw [Group.Native.cascade,defer_loop]
  induction st generalizing s with
  | stop =>
    have test_ : Group.Native.active.target s=some false := by simpa using ports.guard_
    exact ⟨s,Routine.while_done test_,fun _ _ hit => hit,ports,source,.done _⟩

  | @more a ids seed event rs es out js rest visit_ next ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp unique
    have diff : front (a::ids) .nil≠front js .nil :=
      fun eq => miss (suffix next (Arena.front_mem eq))
    have test_ : Group.Native.active.target s=some true := by rw [ports.guard_,decide_eq_true diff]
    obtain ⟨u,step,ext,dest,cur,item⟩ :=
      Delayed.promote_runs hs s visit_ old ports source (fun _ mem => entries _ (List.mem_append_left _ mem))
    obtain ⟨t,loop,growth,at_,result,log⟩ := ih u nd (old.more ext) cur dest
      (fun _ mem => (entries _ (List.mem_append_right _ mem)).more ext)
    have full := Routine.while_step (reg:=11) test_ step loop
    refine ⟨t,full.mono ?_ ?_,fun i v hit => growth _ _ (ext i v hit),at_,result,
      .more (item.more growth) log⟩
    · have pos : 0<charge hs event := by
        unfold charge
        have := visit_.full
        rw [this];positivity
      simp only [List.map_cons,List.sum_cons]
      omega
    · have := step.output_size
      simp only [List.map_cons,List.sum_cons]
      omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Delayed

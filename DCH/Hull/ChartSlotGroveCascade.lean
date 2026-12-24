module

public import DCH.Hull.ChartSlotGrovePromote
public import DCH.Hull.ChartSlotDelayedCascade
import Mathlib.Tactic

/-! The rank loop passes the represented output of each promotion as the first child of the next. -/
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

theorem cascade_runs (hs : Merger.Spec op rep φ C) (s : Registers)
    (st : Group.Stages hs m tab cache j ids seed events out js rs)
    (batch : ∀e∈events,Lift.Balance.EvenInputs e)
    (unique : ids.Nodup) (old : Over m s.heap) (ports : Group.Native.At s ids (front js .nil))
    (source : Rooted hs ranks d s.heap (s.reg 4) seed)
    (entries : ∀r∈rs,StoredAt hs ranks d s.heap (content m tab r) (cache.get r)) :
    let n := (events.map (charge hs)).sum
    ∃t,(defer cascade).Runs s t (210*n+1) (s.size+3*n) ∧ Extends s.heap t.heap ∧
      Group.Native.At t js (front js .nil) ∧ Rooted hs ranks d t.heap (t.reg 4) out ∧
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
      Grove.promote_runs hs s visit_ (batch _ List.mem_cons_self) old ports source (fun _ mem => entries _ (List.mem_append_left _ mem))
    obtain ⟨t,loop,growth,at_,result,log⟩ := ih u (fun e h => batch e (.tail _ h)) nd (old.more ext) cur dest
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


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove

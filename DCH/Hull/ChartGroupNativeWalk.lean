module

public import DCH.Hull.ChartGroupNativePromote
import Mathlib.Tactic

/-! Execute the full rank prefix up to the pointer returned by the
rank probe. Each output feeds the following group and one descriptor
per promotion gives access to the old input chains and the output. -/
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

open Arena (front)
variable {js : List ℕ} {events : List (Outer.Birth rep)} {stop_ history : Word}

inductive Reports (hs : Merger.Spec op rep φ C) (d : JoinDelete.Physical.Directory)
    (H : Rows 9) : Word → List (Outer.Birth rep) → Word → Prop
  | done (x : Word) : Reports hs d H x [] x
  | more {before mid after_ : Word} {b : Outer.Birth rep} {bs : List (Outer.Birth rep)}
      (saved : ItemAt hs d H b before mid) (rest : Reports hs d H mid bs after_) :
      Reports hs d H before (b::bs) after_

theorem suffix (st : Stages hs m tab cache j ids seed events out js rs) : js⊆ids := by
  induction st with
  | stop => exact List.Subset.refl _
  | more _ _ ih => exact fun _ mem => .tail _ (ih mem)

theorem cascade_runs (hs : Merger.Spec op rep φ C) (s : Registers)
    (st : Stages hs m tab cache j ids seed events out js rs)
    (unique : ids.Nodup) (old : Over m s.heap) (ports : At s ids (front js .nil))
    (source : PointsTo d s.heap (s.reg 4) seed)
    (entries : ∀r∈rs,Live d s.heap (content m tab r) (cache.get r)) :
    let n := (events.map (charge hs)).sum
    ∃t,cascade.Runs s t (210*n+1) (s.size+3*n) ∧ Extends s.heap t.heap ∧
      At t js (front js .nil) ∧ PointsTo d t.heap (t.reg 4) out ∧
      Reports hs d t.heap (s.reg 23) events (t.reg 23) := by
  induction st generalizing s with
  | stop =>
    have test_ : active.target s=some false := by simpa using ports.guard_
    exact ⟨s,Routine.while_done test_,fun _ _ hit => hit,ports,source,.done _⟩

  | @more a ids seed event rs es out js rest visit_ next ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp unique
    have diff : front (a::ids) .nil≠front js .nil :=
      fun eq => miss (suffix next (Arena.front_mem eq))
    have test_ : active.target s=some true := by rw [ports.guard_,decide_eq_true diff]
    obtain ⟨u,step,ext,dest,cur,item⟩ :=
      promote_runs hs s visit_ old ports source (fun _ mem => entries _ (List.mem_append_left _ mem))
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

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native

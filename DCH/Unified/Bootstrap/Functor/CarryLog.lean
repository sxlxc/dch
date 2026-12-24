module

public import DCH.Unified.Bootstrap.Functor.PromotionLog
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open Kinetic Parametric Outer Outer.Catalog PrimaryCatalog ChainTree Tournament
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {H : Type} {D : ℕ → ℕ} {A : Instance H D}
  {j : ℕ} {f : Catalog.Frame hs A j}

theorem gather_log (f : Catalog.Frame hs A j) (seed : Outer.Catalog.Tree) (x : Block rep)
    (base level : ℕ) (rs : List (List (Slot j)))
    (aligned : ∀ v ∈ rs.flatten, v.Matches f)
    (sep : Kinetic.Apart (BlockState.primary hs) (x :: rs.flatten.map (slotBlock f))) :
    let P := BlockState.primary hs
    let g := degree j
    let bs := routes rs
    let data := rankData f.epoch.head.blocks.get bs
    let pub := publish (rankBudget j) f.chunks base seed bs (journal hs g level x data).steps
    let dest := (carry P g x data).entry
    PromotionLog j x.lines x.weight (content seed) (consumed rs) pub.changes
      dest.lines dest.weight (content pub.tree) := by
  let P := BlockState.primary hs
  induction rs generalizing seed x base level with
  | nil => exact .stop
  | cons vs rs ih =>
    by_cases stop : vs.length + 1 < degree j
    · simp only [routes, rankData, List.map_cons, journal, carry, List.length_map, stop,
        ite_true, publish, consumed, Kinetic.plan, List.take_zero]
      exact .stop
    let src := x :: vs.map (slotBlock f)
    let next := (group P src).ret
    let made := (Outer.Catalog.build base (rankBudget j) (envelopeStream next).ret).ret
    have all : Kinetic.Apart P (src ++ rs.flatten.map (slotBlock f)) := by
      simpa only [src, List.flatten_cons, List.map_append, List.cons_append] using sep
    have pair : Kinetic.Apart P src := (List.pairwise_append.mp all).1
    obtain ⟨live, mass, trees⟩ := full_contents (f := f) vs
      (fun v m => aligned v (List.mem_append_left _ m))
    have lines : next.lines = x.lines ∪ queueLive (vs.map Slot.operand) := by
      change P.lines (group P src).ret = _
      rw [group_union P src pair]
      exact congrArg (x.lines ∪ ·) live
    have wt : next.weight = x.weight + scanMass vs := by
      change P.weight (group P src).ret = _
      rw [group_weight]
      exact congrArg (x.weight + ·) mass
    have rec_ := ih made.tree next made.next (level+1)
      (fun v m => aligned v (List.mem_append_right _ m)) (merge_apart P src _ all)
    simp only [routes, rankData, List.map_cons, journal, carry, List.length_map, stop,
      ite_false, publish, consumed, Kinetic.plan, List.take_succ_cons]
    have split : (vs.map Slot.route).map f.epoch.head.blocks.get = vs.map (slotBlock f) := by rw [List.map_map]; rfl
    rw [split]
    refine PromotionLog.next base ?_ ?_ ?_
    · rw [(collect_ok _).1, List.map_cons, List.map_cons, ← trees]
      simp only [slotTree, content, List.map_map, Function.comp_def]
    · rw [← lines, ← (envelope_ok next).1]
    · rw [← lines, ← wt]
      exact rec_

end DCH.Unified.Bootstrap.Functor

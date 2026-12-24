module

public import DCH.Unified.Bootstrap.Functor.CarryLog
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

theorem plan_routes (rs : List (List (Slot j))) :
    let q := Kinetic.plan (degree j) rs
    Kinetic.plan (degree j) (routes rs) =
      ⟨q.retired.map Slot.route, q.levels, q.first.map Slot.route, routes q.tail⟩ := by
  induction rs with
  | nil => rfl
  | cons vs rs ih =>
    simp only [routes, List.map_cons] at ih ⊢
    rw [Kinetic.plan, Kinetic.plan, List.length_map]
    split <;> simp only [ih, List.map_append, List.map_nil]

theorem finish_routes (rs : List (List (Slot j))) (v : Slot j) :
    routes ((Kinetic.plan (degree j) rs).finish v) =
      (Kinetic.plan (degree j) (routes rs)).finish v.route := by
  rw [plan_routes]
  simp [routes, Kinetic.Plan.finish]

theorem pending_routes (rs : List (List (Slot j))) (small : ∀ vs ∈ rs, vs.length < degree j) :
    let q := Kinetic.plan (degree j) (routes rs)
    q.first ++ q.tail.flatten = (pending rs).flatten.map Slot.route := by
  obtain ⟨_, _, first, tail, _⟩ := cut_plan rs small
  rw [plan_routes]
  simp only [← first, ← tail, routes, ← List.map_flatten, ← List.map_append]
  cases pending rs <;> simp

theorem insertion_route {p : Point} (z : f.Addition p) :
    ∃ r, z.after.epoch.head.ranks = (Kinetic.plan (degree j) f.epoch.head.ranks).finish r := by
  obtain ⟨raw, head, _⟩ := add_origin hs f.store (degree j) (rankBudget j) p z.data z.returned
  change (f.epoch.head.insert hs (degree j) p).ret = _ at raw
  have sel := (readJournal_ok hs (degree j) 0 f.epoch.head.blocks
    ((BlockState.primary hs).singleton p).ret f.epoch.head.ranks).1
  change ∃ r, z.after.store.head.ranks = _
  rw [← z.updated, ← head]
  cases pool : (Kinetic.plan (degree j) f.epoch.head.ranks).retired ++ f.epoch.head.free with
  | nil => simp [Head.insert, sel, pool] at raw
  | cons r rest =>
    simp only [Head.insert, sel, pool, Option.some.injEq] at raw
    exact ⟨r, (congrArg (fun z : Insertion rep (epochHeight j) => z.head.ranks) raw).symm⟩

theorem active_route (r : Route (epochHeight j)) (bs : Buckets (Route (epochHeight j))) :
    ((Kinetic.plan (degree j) bs).finish r).flatten =
      r :: ((Kinetic.plan (degree j) bs).first ++ (Kinetic.plan (degree j) bs).tail.flatten) := by
  rw [flatten_finish]

theorem map_stable {α β} {xs : List α} {f g : α → β}
    (h : xs.map f = xs.map g) {i} (mem : i ∈ xs) : f i = g i :=
  List.map_inj_left.mp h i mem

end DCH.Unified.Bootstrap.Functor

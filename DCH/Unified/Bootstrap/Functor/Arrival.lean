module

public import DCH.Unified.Bootstrap.Functor.Routes
import Mathlib.Tactic

/-! Identify the destination by its abstract route, independently of the
fresh machine descriptor. All ranks beyond the carry retain their trees. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open Kinetic Parametric Outer Outer.Catalog PrimaryCatalog ChainTree Tournament
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {H : Type} {D : ℕ → ℕ} {A : Instance H D}
  {j : ℕ} {f : Catalog.Frame hs A j}

variable {p : Point} {rs : List (List (Slot j))}

structure Arrival (z : f.Addition p) (rs : List (List (Slot j))) (r : Route (epochHeight j)) : Prop where
  trace : PromotionLog j {p} 1 (content (singletonPatch j f.fresh p).tree)
    (consumed rs) z.data.joins (z.after.epoch.head.blocks.get r).lines
    (z.after.epoch.head.blocks.get r).weight (content (z.after.chunks.get r))
  shape : ∀ v : Slot j, v.route = r →
    routes (publishRanks (consumed rs).length v (pending rs)) = z.after.epoch.head.ranks
  stable : ∀ v ∈ (pending rs).flatten, v.Matches z.after

theorem derive_arrival (z : f.Addition p) (fresh : p ∉ f.epoch.lines)
    (aligned : ∀ v ∈ rs.flatten, v.Matches f)
    (names : routes rs = f.epoch.head.ranks) (small : ∀ vs ∈ rs, vs.length < degree j) :
    ∃ r, Arrival z rs r := by
  obtain ⟨r, shape⟩ := insertion_route z
  let g := degree j
  let h := rankBudget j
  let P := BlockState.primary hs
  let x := (P.singleton p).ret
  let data := rankData f.epoch.head.blocks.get f.epoch.head.ranks
  let steps := (journal hs g 0 x data).steps
  let one := singletonPatch j f.fresh p
  let pub := publish h f.chunks one.next one.tree f.epoch.head.ranks steps
  let dest := (carry P g x data).entry
  obtain ⟨raw, head, _, joins, _⟩ := add_origin hs f.store g h p z.data z.returned
  have events : z.data.primary.births = steps := birth_origin hs f.epoch.head g p z.data.primary raw
  have changes : z.data.joins = pub.changes := by
    change z.data.joins = (publish h f.chunks one.next one.tree f.epoch.head.ranks steps).changes
    rwa [← events]
  let rest := (pending rs).flatten.map Slot.route
  have suffix' : (Kinetic.plan g f.epoch.head.ranks).first ++ (Kinetic.plan g f.epoch.head.ranks).tail.flatten = rest := by
    rw [← names]; exact pending_routes rs small
  have ranks : z.after.epoch.head.ranks.flatten = r :: rest := by
    rw [shape, active_route, suffix']
  have blocks : z.after.epoch.head.ranks.flatten.map z.after.epoch.head.blocks.get =
      dest :: rest.map f.epoch.head.blocks.get := by
    change z.after.store.head.ranks.flatten.map z.after.store.head.blocks.get = _
    rw [← z.updated, ← head, ← suffix']
    exact head_insert_blocks hs f.epoch.head g p z.data.primary raw f.epoch.valid.1.distinct
  have trees : z.after.epoch.head.ranks.flatten.map z.after.chunks.get =
      pub.tree :: rest.map f.chunks.get := by
    change z.after.store.head.ranks.flatten.map z.after.store.chunks.get = _
    rw [← z.updated, ← suffix']
    unfold pub
    rw [← events]
    exact add_layout hs f.store g h p z.data z.returned f.epoch.valid.1.distinct
  rw [ranks, List.map_cons, List.cons.injEq] at blocks trees
  refine ⟨r, ?_, ?_, ?_⟩
  · have trace := gather_log f one.tree x one.next 0 rs aligned (physical_separation f p fresh rs names)
    dsimp only at trace
    rw [names] at trace
    have lines : x.lines = {p} := P.leaf_set _
    have mass : x.weight = 1 := P.leaf_weight p
    rw [lines, mass] at trace
    rw [changes, blocks.1, trees.1]
    exact trace
  · intro v eq
    rw [publish_plan _ small, finish_routes, eq, names, shape]
  · intro v mem
    have here : v.route ∈ rest := List.mem_map_of_mem mem
    have old := aligned v (by rw [cut_ranks rs, List.flatten_append]; exact List.mem_append_right _ mem)
    unfold Slot.Matches
    rw [map_stable blocks.2 here, map_stable trees.2 here]
    exact old

end DCH.Unified.Bootstrap.Functor

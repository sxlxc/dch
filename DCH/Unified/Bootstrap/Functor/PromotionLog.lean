module

public import DCH.Unified.Bootstrap.Functor.Planned
public import DCH.Parametric.AdditionStages
import Mathlib.Tactic

/-! Read the abstract promotion journal as a sequence of complete
physical peer groups. The running weight includes deleted lines. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open Kinetic Parametric Outer Outer.Catalog PrimaryCatalog ChainTree Tournament
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {H : Type} {D : ℕ → ℕ} {A : Instance H D}
  {j : ℕ} {f : Catalog.Frame hs A j}

inductive PromotionLog (j : ℕ) :
    Finset Point → ℕ → List (List Point) → List (List (Slot j)) → List Promotion →
    Finset Point → ℕ → List (List Point) → Prop where
  | stop {L n chunks} : PromotionLog j L n chunks [] [] L n chunks
  | next {L n chunks vs groups} {z : Promotion} {zs after count out}
      (base : ℕ)
      (old : chunks :: vs.map Slot.chunks = z.old.map (List.map Piece.points))
      (issued : (Outer.Catalog.build base (rankBudget j)
        (UpperChain (L ∪ queueLive (vs.map Slot.operand)))).ret = z.issued)
      (rest : PromotionLog j (L ∪ queueLive (vs.map Slot.operand)) (n + scanMass vs)
        (content z.issued.tree) groups zs after count out) :
      PromotionLog j L n chunks (vs :: groups) (z :: zs) after count out

def slotBlock (f : Catalog.Frame hs A j) (v : Slot j) := f.epoch.head.blocks.get v.route
def slotTree (f : Catalog.Frame hs A j) (v : Slot j) := f.chunks.get v.route
def routes (rs : List (List (Slot j))) := rs.map (List.map Slot.route)

theorem merge_apart {K} (P : Primary K) (xs ys : List K) (sep : Kinetic.Apart P (xs ++ ys)) :
    Kinetic.Apart P ((group P xs).ret :: ys) := by
  obtain ⟨pre, post, cross⟩ := List.pairwise_append.mp sep
  refine List.pairwise_cons.mpr ⟨?_, post⟩
  intro v hv
  rw [group_union P xs pre]
  apply Finset.disjoint_left.mpr
  intro p hp pv
  obtain ⟨w, hw, pw⟩ := (mem_blockUnion P xs p).mp hp
  exact Finset.disjoint_left.mp (cross _ hw _ hv) pw pv

theorem full_contents (vs : List (Slot j)) (aligned : ∀ v ∈ vs, v.Matches f) :
    blockUnion (BlockState.primary hs) (vs.map (slotBlock f)) = queueLive (vs.map Slot.operand) ∧
    ((vs.map (slotBlock f)).map (BlockState.primary hs).weight).sum = scanMass vs ∧
    (vs.map (slotTree f)).map content = vs.map Slot.chunks := by
  induction vs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons v vs ih =>
    obtain ⟨live, wt, tree⟩ := aligned v List.mem_cons_self
    obtain ⟨a, b, c⟩ := ih (fun x m => aligned x (.tail _ m))
    change (slotBlock f v).lines ∪ blockUnion _ (vs.map (slotBlock f)) =
        v.live ∪ queueLive (vs.map Slot.operand) ∧
      (slotBlock f v).weight + ((vs.map (slotBlock f)).map (BlockState.primary hs).weight).sum =
        v.weight + scanMass vs ∧
      content (slotTree f v) :: (vs.map (slotTree f)).map content = v.chunks :: vs.map Slot.chunks
    rw [a, b, c, live, wt, tree]
    exact ⟨rfl, rfl, rfl⟩

theorem physical_separation (f : Catalog.Frame hs A j) (p : Point) (fresh : p ∉ f.epoch.lines)
    (rs : List (List (Slot j))) (names : routes rs = f.epoch.head.ranks) :
    Kinetic.Apart (BlockState.primary hs)
      (((BlockState.primary hs).singleton p).ret :: rs.flatten.map (slotBlock f)) := by
  let P := BlockState.primary hs
  have mapped : rs.flatten.map (slotBlock f) =
      f.epoch.head.ranks.flatten.map f.epoch.head.blocks.get := by
    rw [← names, routes, ← List.map_flatten, List.map_map]
    rfl
  rw [mapped, Kinetic.Apart, List.pairwise_cons]
  refine ⟨?_, ?_⟩
  · intro w mem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
    rw [P.leaf_set, Finset.disjoint_singleton_left]
    intro hit
    apply fresh
    rw [← frame_covered f]
    exact mem_covered.mpr ⟨f.store.view f.valid i, List.mem_map_of_mem hi, hit⟩
  · have sep := frame_separate f
    rw [List.pairwise_map]
    unfold separate Outer.Catalog.Store.views at sep
    rw [List.pairwise_map] at sep
    exact sep

end DCH.Unified.Bootstrap.Functor

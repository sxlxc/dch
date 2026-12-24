module

public import DCH.Unified.Bootstrap.Functor.PublishShape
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

variable {rs : List (List (Slot j))} {ps : List Point} {v w : Slot j} {p : Point}

def changeSlot (v w a : Slot j) := if a.route = v.route then w else a

def changeRanks (v w : Slot j) (rs : List (List (Slot j))) := rs.map (List.map (changeSlot v w))

theorem change_uniform {n : ℕ} (h : Uniform j n rs) (g : Slot j → Slot j)
    (mass : ∀ a ∈ rs.flatten, (g a).weight = a.weight) :
    Uniform j n (rs.map (List.map g)) := by
  induction rs generalizing n with
  | nil => trivial
  | cons vs rs ih =>
    refine ⟨?_, ih h.2 (fun a ha => mass _ (List.mem_append_right _ ha))⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (mass _ (List.mem_append_left _ hb)).trans (h.1 b hb)

theorem erase_peers {vs : List (Slot j)} (g : Slot j → Slot j)
    (lines : ∀ a ∈ vs, (g a).live = a.live.erase p) :
    queueLive ((vs.map g).map Slot.operand) = (queueLive (vs.map Slot.operand)).erase p := by
  induction vs with
  | nil => simp [queueLive]
  | cons v vs ih =>
    change (g v).live ∪ queueLive ((vs.map g).map Slot.operand) =
      (v.live ∪ queueLive (vs.map Slot.operand)).erase p
    rw [lines _ List.mem_cons_self, ih (fun a ha => lines _ (.tail _ ha))]
    ext q
    simp only [Finset.mem_union, Finset.mem_erase]
    tauto

theorem change_order (ord : ByRank j rs ps) (g : Slot j → Slot j)
    (lines : ∀ a ∈ rs.flatten, (g a).live = a.live.erase p) :
    ByRank j (rs.map (List.map g)) (ps.filter (· != p)) := by
  induction ord with
  | nil => exact .nil
  | @cons vs rs xs ys all tail ih =>
    rw [List.filter_append]
    refine .cons ?_ (ih (fun a ha => lines _ (List.mem_append_right _ ha)))
    rw [erase_peers g (p := p) (fun a ha => lines _ (List.mem_append_left _ ha)), ← all]
    ext q
    simp [and_comm]

theorem change_flatten (v w : Slot j) (rs : List (List (Slot j))) :
    (changeRanks v w rs).flatten = rs.flatten.map (changeSlot v w) := by
  rw [changeRanks, List.map_flatten]

theorem erased_weights {i cell} (z : f.Erasure i cell)
    (lookup : f.epoch.head.directory.cells i = some cell) (alive : cell.live = true)
    (big : 256 ≤ j) (mon : Monotone D) (k) :
    (z.after.epoch.head.blocks.get k).weight = (f.epoch.head.blocks.get k).weight := by
  obtain ⟨raw, head, _⟩ := remove_origin hs f.store (rankBudget j) f.epoch.valid.2.2 i z.data z.returned
  obtain ⟨v, hit, lines, ret, _, _, _, _, _, _, mass, _⟩ := erase_detailed hs f.epoch.shadow
    f.epoch.count f.epoch.valid mon i cell lookup alive big f.epoch.capacity
  have eq := Option.some.inj (raw.symm.trans ret)
  change (z.after.store.head.blocks.get k).weight = _
  rw [← z.updated, ← head, eq]
  exact mass k

theorem erased_trees {i cell} (z : f.Erasure i cell) (k) :
    z.after.chunks.get k = if k = cell.slot then (z.data.patch.map Patch.tree).getD (f.chunks.get k)
      else f.chunks.get k := by
  have h := erase_layout hs f.store (rankBudget j) f.epoch.valid.2.2 i z.data z.returned k
  rw [z.slot, z.updated] at h
  exact h

end DCH.Unified.Bootstrap.Functor

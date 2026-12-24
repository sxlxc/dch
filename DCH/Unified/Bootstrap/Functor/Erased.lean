module

public import DCH.Unified.Bootstrap.Functor.EraseShape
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

variable {rs : List (List (Slot j))} {v w : Slot j} {i : Address} {cell : Cell (epochHeight j)}

structure Erased (z : f.Erasure i cell) (rs : List (List (Slot j))) (v w : Slot j) : Prop where
  addr : w.addr = v.addr
  route : w.route = v.route
  weight : w.weight = v.weight
  mass : ∀ a ∈ rs.flatten, (changeSlot v w a).weight = a.weight
  live : ∀ a ∈ rs.flatten, (changeSlot v w a).live = a.live.erase cell.line
  correct : ∀ a ∈ (changeRanks v w rs).flatten, a.Matches z.after
  routesEq : routes (changeRanks v w rs) = z.after.epoch.head.ranks

theorem derive_erased (z : f.Erasure i cell)
    (lookup : f.epoch.head.directory.cells i = some cell) (alive : cell.live = true)
    (big : 256 ≤ j) (mon : Monotone D)
    (aligned : ∀ a ∈ rs.flatten, a.Matches f) (names : routes rs = f.epoch.head.ranks)
    (nd : (rs.flatten.map Slot.route).Nodup) (mem : v ∈ rs.flatten) (owner : v.route = cell.slot)
    (addr : w.addr = v.addr) (route : w.route = v.route) (weight : w.weight = v.weight)
    (lines : w.live = (z.after.epoch.head.blocks.get cell.slot).lines)
    (chunks : w.chunks = content ((z.data.patch.map Patch.tree).getD (f.chunks.get cell.slot))) :
    Erased z rs v w := by
  have unique : ∀ a ∈ rs.flatten, a.route = v.route → a = v :=
    fun a ha eq => List.inj_on_of_nodup_map nd ha mem eq
  have keep (a : Slot j) : (changeSlot v w a).route = a.route := by
    unfold changeSlot; split
    next h => exact route.trans h.symm
    next => rfl
  have mass (a) (ha : a ∈ rs.flatten) : (changeSlot v w a).weight = a.weight := by
    unfold changeSlot; split
    next h => rw [unique a ha h, weight]
    next => rfl
  refine ⟨addr, route, weight, mass, ?_, ?_, ?_⟩
  · intro a ha
    have old := aligned a ha
    unfold changeSlot
    split
    next eq => rw [lines, z.blocks, ite_eq_left rfl, old.1, eq, owner]
    next ne =>
      exact (Finset.erase_eq_of_notMem (fun h => ne ((old.owner lookup alive h).trans owner.symm))).symm
  · intro a ha
    rw [change_flatten] at ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    obtain ⟨old, wt, tree⟩ := aligned q hq
    unfold Slot.Matches
    rw [keep, erased_weights z lookup alive big mon, mass _ hq, wt, erased_trees]
    by_cases eq : q.route = v.route
    · rw [changeSlot, ite_eq_left eq, eq, owner, ite_eq_left rfl]
      exact ⟨lines, rfl, chunks⟩
    · have ne := show q.route ≠ cell.slot from fun e => eq (e.trans owner.symm)
      rw [changeSlot, ite_eq_right eq, z.blocks, ite_eq_right ne, ite_eq_right ne]
      exact ⟨old, rfl, tree⟩
  · rw [z.ranks, ← names, routes, changeRanks, routes, List.map_map]
    apply List.map_congr_left
    intro vs _
    simp [List.map_map, Function.comp_def, keep]

theorem Erased.shape {z : f.Erasure i cell} {l l' : Layout j}
    (out : Erased z l.ranks v w) (old : RankShape l)
    (ranks : l'.ranks = changeRanks v w l.ranks) (points : l'.points = l.points.filter (· != cell.line))
    (free : l'.free = []) : RankShape l' := by
  refine ⟨?_, ?_, free⟩
  · rw [ranks]; exact change_uniform old.weight _ out.mass
  · rw [ranks, points]; exact change_order old.order _ out.live

end DCH.Unified.Bootstrap.Functor

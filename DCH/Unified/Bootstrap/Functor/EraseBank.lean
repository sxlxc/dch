module

public import DCH.Unified.Bootstrap.Functor.Erased
import Mathlib.Tactic

/-! Exactly one block changes potential on deletion. The rank credit of
that block and the entire bank of every other block carry through. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open Kinetic Parametric Outer Outer.Catalog PrimaryCatalog ChainTree Tournament
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {H : Type} {D : ℕ → ℕ} {A : Instance H D}
  {j : ℕ} {f : Catalog.Frame hs A j}

variable {M : PhysMerger} {J : PhysJoinDelete M} {rs : List (List (Slot j))}
  {vs : List (Slot j)} {v w : Slot j} {work fee : ℕ}

theorem unchanged_list (no : v.route ∉ vs.map Slot.route) :
    vs.map (changeSlot v w) = vs := by
  conv => rhs; rw [← List.map_id vs]
  exact List.map_congr_left (fun a ha => ite_eq_right (fun h => no (List.mem_map.mpr ⟨a, ha, h⟩)))

theorem unchanged_groups (no : v.route ∉ rs.flatten.map Slot.route) :
    changeRanks v w rs = rs := by
  conv => rhs; rw [← List.map_id rs]
  apply List.map_congr_left
  intro vs h
  exact unchanged_list (v := v) (w := w) (fun mem => no (by
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨a, List.mem_flatten.mpr ⟨vs, h, ha⟩, eq⟩))

theorem peer_bank (k : ℕ) (nd : (vs.map Slot.route).Nodup) (mem : v ∈ vs)
    (weight : w.weight = v.weight)
    (pay : work + blockPotential J j w.phi w.live ≤ blockPotential J j v.phi v.live + fee) :
    work + ((vs.map (changeSlot v w)).map (slotBank J k)).sum ≤
      (vs.map (slotBank J k)).sum + fee := by
  induction vs with
  | nil => contradiction
  | cons a vs ih =>
    obtain ⟨miss, tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | rest
    · rw [List.map_cons, unchanged_list miss, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      simp only [changeSlot, ite_true, slotBank, weight]
      omega
    · have ne : a.route ≠ v.route := fun e => miss (e.symm ▸ List.mem_map_of_mem rest)
      have rec_ := ih tail rest
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        show changeSlot v w a = a from ite_eq_right ne]
      omega

theorem erase_bank (k : ℕ) (nd : (rs.flatten.map Slot.route).Nodup) (mem : v ∈ rs.flatten)
    (weight : w.weight = v.weight)
    (pay : work + blockPotential J j w.phi w.live ≤ blockPotential J j v.phi v.live + fee) :
    work + tournamentBank J k (changeRanks v w rs) ≤ tournamentBank J k rs + fee := by
  induction rs generalizing k with
  | nil => contradiction
  | cons vs rs ih =>
    rw [List.flatten_cons, List.map_append] at nd
    obtain ⟨front, tail, apart⟩ := List.nodup_append.mp nd
    change work + (((vs.map (changeSlot v w)).map (slotBank J k)).sum +
      tournamentBank J (k-1) (changeRanks v w rs)) ≤ _
    rw [tournamentBank]
    rcases List.mem_append.mp mem with here | there
    · have one := peer_bank k front here weight pay
      rw [unchanged_groups (fun m => apart _ (List.mem_map_of_mem here) _ m rfl)]
      omega
    · have one := ih (k-1) tail there
      rw [unchanged_list (fun m => apart _ m _ (List.mem_map_of_mem there) rfl)]
      omega

end DCH.Unified.Bootstrap.Functor

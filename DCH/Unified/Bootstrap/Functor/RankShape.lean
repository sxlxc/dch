module

public import DCH.Unified.Bootstrap.Functor.Arrival
import Mathlib.Tactic

/-! The live scan is grouped in increasing rank. Within a rank no
geometric ordering is required. The mass of each block counts every
insertion that contributed to it, including erased points. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open Kinetic Parametric Outer Outer.Catalog PrimaryCatalog ChainTree Tournament
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {H : Type} {D : ℕ → ℕ} {A : Instance H D}
  {j : ℕ} {f : Catalog.Frame hs A j}

variable {vs : List (Slot j)} {rs gs : List (List (Slot j))} {ps : List Point} {n : ℕ}

theorem rank_cons : rankLive (vs :: rs) = queueLive (vs.map Slot.operand) ∪ rankLive rs := by
  simp only [rankLive, List.flatten_cons, List.map_append, queueLive, List.foldr_append]
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.foldr_cons, ih, Finset.union_assoc]

theorem rank_append : rankLive (gs ++ rs) = rankLive gs ∪ rankLive rs := by
  induction gs with
  | nil => exact (Finset.empty_union _).symm
  | cons v vs ih => rw [List.cons_append, rank_cons, rank_cons, ih, Finset.union_assoc]

theorem ByRank.split (ord : ByRank j (gs ++ rs) ps) :
    ∃ xs ys, ps = xs ++ ys ∧ xs.toFinset = rankLive gs ∧ ByRank j rs ys := by
  induction gs generalizing ps with
  | nil => exact ⟨[], ps, rfl, rfl, ord⟩
  | cons vs gs ih =>
    cases ord with
    | @cons _ _ xs ys all tail =>
      obtain ⟨zs, ws, rfl, done, end_⟩ := ih tail
      exact ⟨xs ++ zs, ws, (List.append_assoc ..).symm, by
        rw [List.toFinset_append, all, done, rank_cons], end_⟩

theorem take_rank {xs ys : List Point} {A : Finset Point}
    (nd : (xs ++ ys).Nodup) (all : xs.toFinset = A) :
    (xs ++ ys).takeWhile (fun p => decide (p ∈ A)) = xs := by
  have left : ∀ p ∈ xs, decide (p ∈ A) = true :=
    fun p m => decide_eq_true (all ▸ List.mem_toFinset.mpr m)
  have right : ∀ p ∈ ys, decide (p ∈ A) = false := by
    intro p m
    exact decide_eq_false (fun hit => (List.nodup_append.mp nd).2.2 _ (List.mem_toFinset.mp
      (all.symm ▸ hit)) p m rfl)
  clear all nd
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [right y List.mem_cons_self]
  | cons x xs ih =>
    simp only [List.cons_append, List.takeWhile_cons, left x List.mem_cons_self, ite_true]
    exact congrArg (x :: ·) (ih (fun p h => left p (.tail _ h)))

theorem RankShape.walkers {l : Layout j} (shape : RankShape l) (nd : l.points.Nodup) :
    (Functor.walkers l).toFinset = rankLive (consumed l.ranks) := by
  have ord := shape.order
  rw [cut_ranks l.ranks] at ord
  obtain ⟨xs, ys, split, cover, _⟩ := ord.split
  rw [split] at nd
  unfold Functor.walkers selected
  rw [split, take_rank nd cover, cover]

theorem uniform_mass (h : ∀ v ∈ vs, v.weight = n) : scanMass vs = vs.length * n := by
  induction vs with
  | nil => simp [scanMass]
  | cons v vs ih =>
    change v.weight + scanMass vs = (vs.length + 1) * n
    rw [h v List.mem_cons_self, ih (fun w hw => h w (.tail _ hw)), Nat.add_mul, one_mul, Nat.add_comm]

theorem rank_mass (uniform : Uniform j n (vs :: rs)) (full : vs.length + 1 = degree j) :
    n + scanMass vs = n * degree j := by
  rw [uniform_mass uniform.1, ← full]
  ring

theorem uniform_publish (unif : Uniform j n (gs ++ rs))
    (full : ∀ peers ∈ gs, peers.length + 1 = degree j) (v : Slot j)
    (mass : v.weight = n + (gs.map scanMass).sum) :
    Uniform j n (publishRanks gs.length v rs) := by
  induction gs generalizing n with
  | nil =>
    have eq : v.weight = n := by simpa using mass
    cases rs with
    | nil => exact ⟨by simpa using eq, trivial⟩
    | cons vs rs =>
      exact ⟨List.forall_mem_cons.mpr ⟨eq, unif.1⟩, unif.2⟩
  | cons vs gs ih =>
    refine ⟨by simp, ih unif.2 (fun ps h => full ps (.tail _ h)) ?_⟩
    rw [← rank_mass unif (full vs List.mem_cons_self), Nat.add_assoc]
    exact mass

end DCH.Unified.Bootstrap.Functor

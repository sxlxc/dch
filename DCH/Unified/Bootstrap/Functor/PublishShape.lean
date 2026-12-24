module

public import DCH.Unified.Bootstrap.Functor.RankShape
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

variable {rs gs : List (List (Slot j))} {ps : List Point} {v : Slot j} {p : Point}

theorem PromotionLog.result {L n chunks zs after count out}
    (log : PromotionLog j L n chunks gs zs after count out) :
    after = L ∪ rankLive gs ∧ count = n + (gs.map scanMass).sum := by
  induction log with
  | stop => exact ⟨(Finset.union_empty _).symm, rfl⟩
  | next _ _ _ _ ih =>
    rw [rank_cons, ← Finset.union_assoc, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    exact ih

theorem publish_order (ord : ByRank j (gs ++ rs) ps)
    (lines : v.live = {p} ∪ rankLive gs) :
    ByRank j (publishRanks gs.length v rs) (p :: ps) := by
  obtain ⟨xs, ys, rfl, all, tail⟩ := ord.split
  have body : ByRank j ((v :: rs.head?.getD []) :: rs.drop 1) (p :: (xs ++ ys)) := by
    cases tail with
    | nil =>
      rw [List.append_nil]
      have head : (p :: xs).toFinset = queueLive ([v].map Slot.operand) := by
        change _ = v.live ∪ ∅
        simp [lines, all]
      simpa using ByRank.cons (ys := []) head .nil
    | @cons vs rs zs ws first more =>
      have head : (p :: (xs ++ zs)).toFinset = queueLive ((v :: vs).map Slot.operand) := by
        change _ = v.live ∪ queueLive (vs.map Slot.operand)
        simp [lines, all, first]
      rw [← List.append_assoc]
      exact .cons head more
  unfold publishRanks
  generalize gs.length = n
  clear lines all
  induction n with
  | zero => exact body
  | succ n ih => rw [List.replicate_succ, List.cons_append]; exact .cons (xs := []) rfl ih

theorem publish_shape {l l' : Layout j}
    (sh : RankShape l) (small : ∀ vs ∈ l.ranks, vs.length < degree j)
    (z : f.Addition p) {r} (arr : Arrival z l.ranks r) (route : v.route = r)
    (matched : v.Matches z.after)
    (ranks : l'.ranks = publishRanks (consumed l.ranks).length v (pending l.ranks))
    (order : l'.points = p :: l.points) (free : l'.free = []) : RankShape l' := by
  obtain ⟨live, weight, _⟩ := matched
  rw [route] at live weight
  have unif := sh.weight
  have ord := sh.order
  rw [cut_ranks l.ranks] at unif ord
  refine ⟨?_, ?_, free⟩
  · rw [ranks]
    exact uniform_publish unif (cut_plan _ small).2.2.2.2 v (weight.trans arr.trace.result.2)
  · rw [ranks, order]
    exact publish_order ord (live.trans arr.trace.result.1)

end DCH.Unified.Bootstrap.Functor

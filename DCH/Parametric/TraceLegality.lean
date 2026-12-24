module

public import DCH.Parametric.CostTrace
public import DCH.IntervalTree.HistoryAppend
import Mathlib.Tactic

/-! Reconstruct the accumulated physical secondary run from the very
same mixed primary history. General position is required only on the
historical input, and no resident, capacity, or endpoint proof is
assumed as an invariant of the user's trace. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Dynamic
open Kinetic Tournament IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

theorem CostTrace.index {s : Dynamic hs A hp point tag j} {ps d cs w prim} (r : CostTrace s ps d cs w prim) :
    (SecondaryCall.run hp point tag j (Maintenance.start hp) cs).ret=s.index := by
  induction r with
  | start => rfl
  | @add s ps d cs w b prev p big room fresh tk ih =>
    rw [SecondaryCall.run_append]; dsimp only; rw [ih]; exact Added.applied ..
  | @erase s ps d cs w b prev i c lookup live big mon ih =>
    rw [SecondaryCall.run_append]; dsimp only; rw [ih]; exact Removed.applied ..

theorem pair_sub {S T : Set Point} (h : S⊆T) (gen : PairSeparated T) : PairSeparated S :=
  fun l hl r hr lr u hu v hv uv => gen l (h hl) r (h hr) lr u (h hu) v (h hv) uv

theorem CostTrace.legal {s : Dynamic hs A hp point tag j} {ps d cs w prim} (r : CostTrace s ps d cs w prim)
    (gen : PairSeparated (↑ps.toFinset : Set Point)) :
    SecondaryCall.LegalTrace hp point tag j (Maintenance.start hp) cs := by
  induction r with
  | start => trivial
  | @add s ps d cs w b prev p big room fresh tk ih =>
    have sub : ps.toFinset⊆(ps++[p]).toFinset := Finset.subset_iff.mpr (fun a m => List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp m)))
    have here : Insert.insert p s.outer.epoch.lines⊆(ps++[p]).toFinset := by
      intro a m; rcases Finset.mem_insert.mp m with rfl|m
      · simp
      · exact sub (prev.live m)
    rw [SecondaryCall.legal_append,prev.index]
    exact ⟨ih (pair_sub sub gen),insert_legal hp point tag s p big room fresh tk (pair_sub here gen)⟩
  | @erase s ps d cs w b prev i c lookup live big mon ih =>
    rw [SecondaryCall.legal_append,prev.index]
    exact ⟨ih gen,erase_legal hp point tag s i c lookup live big mon (pair_sub prev.live gen)⟩

theorem CostTrace.secondary_work {s : Dynamic hs A hp point tag j} {ps d cs w prim} (r : CostTrace s ps d cs w prim)
    (gen : PairSeparated (↑ps.toFinset : Set Point)) (big : 256≤j) (mon : Monotone E) :
    let K := (cs.map SecondaryCall.chunks).sum
    let fs := SecondaryCall.sumFails hp point tag j (Maintenance.start hp) cs
    let out := SecondaryCall.run hp point tag j (Maintenance.start hp) cs
    out.time ≤ (1100001*(800*hp.factor+4000))*(2*K+2^j)*j+SecondaryCall.bill hp tag j cs fs := by
  let K := (cs.map SecondaryCall.chunks).sum
  have ⟨vol,_⟩ := r.volume
  have reach := vol.entries.1
  have ⟨count,live,_,bank⟩ := reach.counts
  have cap : ps.length≤2^(j+1) := count ▸ s.outer.epoch.capacity
  have hpos : 0<rankBudget j := Nat.add_pos_left (by decide) _
  have pay : K*rankBudget j ≤ (7*(ps.length+d))*rankBudget j := by
    rw [Nat.mul_comm 7 _,Nat.mul_assoc]; exact (Nat.le_add_right ..).trans bank
  have enough := Nat.le_of_mul_le_mul_right pay hpos
  have room : 2*K≤2^(j+6) := by rw [pow_succ] at cap; rw [pow_add,show (2:ℕ)^6=64 by decide]; omega
  exact ((r.legal gen).history).epoch big mon room

end DCH.Parametric.Outer.Catalog.Dynamic

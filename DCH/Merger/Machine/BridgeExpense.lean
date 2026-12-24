module

public import DCH.Merger.Machine.BridgeDirectory
public import DCH.Merger.RemoveBypasses

/-! Native cost of a family of searches installed from one bounded
set of damaged bridge rows. The two terms charge terminal tests and
the actual, distinct source points from which searches move. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open scoped Classical
open BypassTable

def searchCost (k : ℕ) := setup.cost+1+walkBudget (k+1)+1+install.cost

theorem searchCost_affine (k : ℕ) : searchCost k=searchCost 0+k*(iteration.cost+2) := by
  simp only [searchCost,walkBudget]; ring

def visited (E : Finset (Point×Point)) (run : Point×Point→ExecutedSearch) :=
  E.biUnion (fun e => (run e).departed.toFinset)

theorem native_search_budget {S : Finset Point} {E P : Finset (Point×Point)}
    (run : Point×Point→ExecutedSearch) (edges : ∀ e∈E,Adjacent (upperVertices S) e.1 e.2)
    (found : ∀ e∈E,(run e).finish=e) (tables : ∀ e∈E,(run e).UsesTable P) (small : P.card≤12) :
    ∑ e∈E,searchCost (run e).departed.length ≤ E.card*searchCost 0+(visited E run).card*14*(iteration.cost+2) := by
  let Q := visited E run
  have certified := executedRuns_valid run edges found tables
  have covered (e) (he : e∈E) : (run e).departed.toFinset ⊆ Q := Finset.subset_biUnion_of_mem (fun e => (run e).departed.toFinset) he
  have count (e) (he : e∈E) : (run e).departed.length=∑q∈Q,(run e).departed.count q := by
    rw [←List.sum_toFinset_count_eq_length]
    apply Finset.sum_subset (covered e he)
    intro q _ outside; simpa using (List.count_eq_zero.mpr (fun m => outside (List.mem_toFinset.mpr m)))
  have total : ∑e∈E,(run e).departed.length ≤ Q.card*14 := by
    calc
      _ = ∑e∈E,∑q∈Q,(run e).departed.count q := Finset.sum_congr rfl count
      _ = ∑q∈Q,∑e∈E,(run e).departed.count q := Finset.sum_comm
      _ ≤ ∑q∈Q,14 := Finset.sum_le_sum (fun q _ => ((bridgeMoveMultiplicity certified q).2).trans (by omega))
      _ = _ := by simp
  rw [Finset.sum_congr rfl (g:=fun e => searchCost 0+(run e).departed.length*(iteration.cost+2)) (fun e _ => searchCost_affine _)]
  rw [Finset.sum_add_distrib,←Finset.sum_mul]
  simpa [Q] using Nat.add_le_add_left (Nat.mul_le_mul_right (iteration.cost+2) total) (E.card*searchCost 0)

end DCH.Merger.Physical.BridgeCode

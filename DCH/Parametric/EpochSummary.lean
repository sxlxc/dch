module

public import DCH.Parametric.TraceVolume
public import DCH.Parametric.TicketEdits

/-! The fixed-epoch primary bound needs no separately supplied kinetic
heap. Choose the instance obtained by the two verified kinetic rounds.
Tickets for finite traces exist even if coordinates recur. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament IntervalTree Cslib.Algorithms.Lean
open scoped Classical

/-- A finite set of possible input coordinates admits unambiguous
tickets. This is a semantic description of the ticket values. -/
theorem finite_tickets (input : List Point) :
    ∃ (point : ℕ→Point) (tag : Point→ℕ), ∀ p ∈ input, point (tag p)=p := by
  refine ⟨fun i => input[i]?.getD (0,0),fun p => input.idxOf p,?_⟩
  intro p m
  change input[input.idxOf p]?.getD (0,0)=p
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem m),Option.getD_some]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem m)

theorem epoch_primary_time {σ ops rep φ C j base} (hs : Merger.Spec (σ := σ) ops rep φ C)
    {v : Frame hs (historicalKineticHeap (BlockState.primary hs)) j} {cs ps d work k}
    (run : Trace (Frame.empty hs (historicalKineticHeap (BlockState.primary hs)) j base) cs ps d work k v)
    (big : 256≤j) :
    let P := BlockState.primary hs
    let A := historicalKineticHeap P
    work ≤ 24000*(A.factor+P.factor+1)*(j+1)*(ps.length+d) ∧ k ≤ 7*(ps.length+d) := by
  let P := BlockState.primary hs
  let A := historicalKineticHeap P
  let f := A.factor+P.factor+1
  obtain ⟨workBound,items⟩ := epoch_bounds hs A j base run
  have log := (epoch_scales big).2.2.1
  have tight : degreeLog j ≤ j := (Nat.sub_le ..).trans (Nat.log_le_self ..)
  have pay : Frame.eraseFee hs A j ≤ 24000*f*(j+1) := by
    change 6000*f*(j+1)+7*A.factor*(logBudget (2*blockCap j)+1) ≤ _
    have localCost : logBudget (2*blockCap j)+1 ≤ 9*(j+1) := by omega
    have weighted := Nat.mul_le_mul_left (7*A.factor) localCost
    dsimp [f]; nlinarith only [weighted,Nat.zero_le (P.factor*j)]
  have add : Frame.addFee hs A j ≤ 24000*f*(j+1) := Nat.mul_le_mul_left _ (Nat.le_succ j)
  have total := Nat.add_le_add (Nat.mul_le_mul_left ps.length add) (Nat.mul_le_mul_left d pay)
  exact ⟨workBound.trans (total.trans_eq (by ring)),items⟩

end DCH.Parametric.Outer.Catalog

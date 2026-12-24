module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanLedger
public import DCH.Unified.Merger.TwoPhaseEngine.MixedSegments
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

abbrev Ops := List (ℕ × ℕ)
def turnLog (ops : Ops) : Ops := ops.map fun op => (op.1 + 70,Mixed.price)

private theorem turn_allowance : opFee + 70 ≤ Mixed.price := by
  unfold opFee Mixed.price Mixed.unscaled
  rw [Nat.mul_add,Nat.mul_add _ probeFee 332]
  omega

private theorem raise_log {a b : ℕ} {ops : Ops}
    (trace : TreeBill.Trace a b ops) (fee : ∀ op ∈ ops, op.2 = opFee) :
    TreeBill.Trace a b (turnLog ops) ∧
      ((turnLog ops).map Prod.fst).sum = (ops.map Prod.fst).sum + 70*ops.length := by
  induction trace with
  | nil => exact ⟨.nil _,by simp [turnLog]⟩
  | cons bill _ ih =>
    have price := fee _ List.mem_cons_self
    obtain ⟨rest,pay⟩ := ih (fun _ m => fee _ (.tail _ m))
    refine ⟨.cons ?_ rest,?_⟩
    · have bound := turn_allowance
      simp only at price
      unfold TreeBill at bill ⊢
      omega
    simp only [turnLog,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at pay ⊢
    omega

/-- Convert measured comparison work into whole slice units once per scan. -/
def sliceUnits (n : ℕ) := (n + C_slice - 1) / C_slice

theorem sliceUnits_bound (n : ℕ) :
    n ≤ C_slice * sliceUnits n ∧ C_slice * sliceUnits n < n + C_slice := by
  have pos : 0 < C_slice := by unfold C_slice Scan.fee;omega
  have div := Nat.mod_add_div (n + C_slice - 1) C_slice
  have lt := Nat.mod_lt (n + C_slice - 1) pos
  unfold sliceUnits
  omega

variable {S T : Finset Point} {H : Finset Shortcut} {jobs : List (Job S T H)}
  {ys : List SiteData} {rs : List (Report S T H)} {ops : Ops} {work total : ℕ}

theorem Priced.ledger (priced : Priced ops.length rs total)
    (trace : TreeBill.Trace (reserve jobs []) (archiveReserve ys) ops)
    (fee : ∀ op ∈ ops, op.2 = opFee) (count : ops.length = jobs.length + 2*decisions rs)
    (run : work = (ops.map Prod.fst).sum + total + 2*ops.length + 1) :
    ∃ entries : List (PhaseEvent S T H × Point),
      (entries.map Prod.fst : Multiset _) = reportEvents rs ∧ entries.length = decisions rs ∧
      (∀ p ∈ entries, p.2 ∈ ClippedChain T ∅ ∧ p.2.1 ≤ p.1.pivot.p.1) ∧
      Mixed.Segment (jobs.map Job.z) ys
        (sliceUnits (entries.map measured).sum) (decisions rs) work := by
  obtain ⟨entries,eq,starts,pay⟩ := priced
  have len := reportEvents_card rs
  rw [←eq,Multiset.coe_card,List.length_map] at len
  obtain ⟨tr,price⟩ := raise_log trace fee
  rw [reserve,show archiveReserve [] = 0 from rfl,Nat.add_zero] at tr
  refine ⟨entries,eq,len,starts,⟨turnLog ops,tr,?_,?_,?_⟩⟩
  · intro op m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  · simp only [turnLog,List.length_map]
    omega
  have le := (sliceUnits_bound (entries.map measured).sum).1
  simp only [price]
  omega

end DCH.Unified.Merger.TwoPhaseEngine.Refine

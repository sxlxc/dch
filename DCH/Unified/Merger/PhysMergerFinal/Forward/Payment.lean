module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Machine
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Forest
import Mathlib.Tactic

/-! Charge the six extra instructions per marked turn directly to the
existing tree allowance. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Decode
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open MergerCharges
def markedLog (ops : Ops) : Ops := ops.map fun op => (op.1 + 76,Mixed.price)

private theorem turn_allowance : opFee + 76 ≤ Mixed.price := by
  unfold opFee Mixed.price Mixed.unscaled
  rw [Nat.mul_add,Nat.mul_add _ probeFee 332]
  omega

private theorem raise_log {a b : ℕ} {ops : Ops}
    (trace : TreeBill.Trace a b ops) (fee : ∀ op ∈ ops, op.2 = opFee) :
    TreeBill.Trace a b (markedLog ops) ∧
      ((markedLog ops).map Prod.fst).sum = (ops.map Prod.fst).sum + 76*ops.length := by
  induction trace with
  | nil => exact ⟨.nil _,by simp [markedLog]⟩
  | cons bill _ ih =>
    have price := fee _ List.mem_cons_self
    obtain ⟨rest,pay⟩ := ih (fun _ m => fee _ (.tail _ m))
    refine ⟨.cons ?_ rest,?_⟩
    · have bound := turn_allowance
      simp only at price
      unfold TreeBill at bill ⊢
      omega
    simp only [markedLog,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at pay ⊢
    omega

variable {S T : Finset Point} {H : Finset Shortcut} {jobs : List (Job S T H)}
  {ys : List SiteData} {rs : List (Report S T H)} {ops : Ops} {work total : ℕ}

theorem ledger (priced : Priced ops.length rs total)
    (trace : TreeBill.Trace (reserve jobs []) (archiveReserve ys) ops)
    (fee : ∀ op ∈ ops, op.2 = opFee) (count : ops.length = jobs.length + 2*decisions rs)
    (run : work = (ops.map Prod.fst).sum + total + 8*ops.length + 1) :
    ∃ entries : List (PhaseEvent S T H × Point),
      (entries.map Prod.fst : Multiset _) = reportEvents rs ∧ entries.length = decisions rs ∧
      (∀ p ∈ entries, Nearest p) ∧
      Mixed.Segment (jobs.map Job.z) ys
        (sliceUnits (entries.map measured).sum) (decisions rs) work := by
  obtain ⟨entries,eq,starts,pay⟩ := priced
  have len := reportEvents_card rs
  rw [←eq,Multiset.coe_card,List.length_map] at len
  obtain ⟨tr,price⟩ := raise_log trace fee
  rw [Refine.reserve,show archiveReserve [] = 0 from rfl,Nat.add_zero] at tr
  refine ⟨entries,eq,len,starts,⟨markedLog ops,tr,?_,?_,?_⟩⟩
  · intro op m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  · simp only [markedLog,List.length_map]
    omega
  have le := (sliceUnits_bound (entries.map measured).sum).1
  simp only [price]
  omega



end DCH.Unified.Merger.PhysMergerFinal.Start.Forward

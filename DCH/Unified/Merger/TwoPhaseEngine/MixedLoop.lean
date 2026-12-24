module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedTurn
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Mixed
open Dispatch Phase
open MergerCharges (TreeBill)
variable {start s : State} {xs tail done : List SiteData} {z : SiteData}
  {tested picked rays picks limit : ℕ} {b : Phase.Queue}

def depth (b : Phase.Queue) (picks : ℕ) := rank b.todo + 10*(picks-b.picked)

structure Paid (b res : Phase.Queue) (k : ℕ) (ops : List (ℕ × ℕ)) : Prop where
  trace : TreeBill.Trace (held b) (held res) ops
  fees : ∀ op ∈ ops, op.2 = price
  calls : ops.length + rank res.todo + 10*b.picked ≤ rank b.todo + 10*res.picked
  cost : k + C_slice*b.tested ≤ (ops.map Prod.fst).sum + C_slice*res.tested + 1
  sum : (ops.map Prod.fst).sum + held res ≤ held b + unscaled*ops.length

theorem loop (ok : Consistent start xs limit rays picks) (seen : Visit start xs s b) :
    ∃ t res k ops, Mixed.visit.Runs s t k limit ∧
      Visit start xs t res ∧ res.todo = [] ∧ Paid b res k ops := by
  generalize eq : depth b picks = n
  induction n using Nat.strong_induction_on generalizing b s with
  | h n ih =>
  have zero : s.reg (slot (arg 9)) = .nil := seen.registers.zero ok.zero
  obtain ⟨size,_,bound⟩ := ok.cap seen
  rcases b with ⟨_|⟨z,tail⟩,done,tested,picked⟩
  · obtain ⟨head,_⟩ := ok.empty seen
    exact ⟨s,_,1,[],(whileNeq_done (head.trans zero.symm)).mono le_rfl size,seen,rfl,
      .nil _,by simp,by simp,by simp [Nat.add_comm],by simp⟩
  obtain ⟨t,sites,spent,k,go,reach,drop,bill⟩ := turn ok seen
  have less : depth (Phase.next (action z) tail done sites tested picked spent) picks < n := by
    have := (ok.cap reach).2.2
    rw [←eq]
    simp only [depth,Phase.next] at this bound drop ⊢
    omega
  obtain ⟨v,res,j,ops,rest,last,emp,paid⟩ := ih _ less reach rfl
  have ne : s.reg (port 0) ≠ s.reg (slot (arg 9)) := by rw [(ok.live seen).2.1,zero];simp
  have sz := go.output_size
  have tr : TreeBill _ _ _ price := TreeBill.weighted bill
  refine ⟨v,res,_,_,(whileNeq_step ne go rest).mono le_rfl (by omega),last,emp,
    .cons tr paid.trace,?_,?_,?_,?_⟩
  · intro op m
    rcases List.mem_cons.mp m with rfl|h
    · rfl
    exact paid.fees op h
  · have h := paid.calls
    simp only [List.length_cons,Phase.next] at h drop ⊢
    omega
  · have h := paid.cost
    simp only [List.map_cons,List.sum_cons,Phase.next,Nat.mul_add] at h ⊢
    omega
  have h := paid.sum
  rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
  omega

end Mixed

end DCH.Unified.Merger.TwoPhaseEngine

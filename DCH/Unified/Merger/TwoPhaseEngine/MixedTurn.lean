module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedVisit
public import DCH.Unified.Merger.MergerCharges.Trees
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

def unscaled := probeFee + 332
def price := (1 + MergerReplace.oracleCost)*unscaled
def held (b : Phase.Queue) := archiveReserve b.todo + archiveReserve b.done

private theorem ray_reserve {u t : State} {l r w : Word} {act : Action} {sites : List SiteData}
    {spent : ℕ} (out : LocalOutput s u t z l r w act sites spent) (yes : spent ≠ 0) :
    archiveReserve sites = siteReserve z := by
  cases out with
  | @ray back y stop d a b rt S T G τ c _ _ eq =>
    subst y
    cases back <;> rfl
  | _ => contradiction

private theorem small_fee (a : Action) : branchFee a ≤ probeFee + 129 := by
  cases a <;> simp only [branchFee] <;> omega

private theorem charge {a b c p q f w k e : ℕ}
    (parts : a + b = c) (small : f ≤ e + 129) (pay : k + c ≤ p + w + f + 54)
    (scan : w = 0 ∨ c = p) (r : ℕ) :
    53+1+(k+83+1+9)+2-w+(a+q+(b+r)) ≤ p+q+r+(e+332) := by omega

/-- A nonzero scan length can only belong to a ray turn, which leaves
the reserve unchanged. Charge only the remaining work to the tree. -/
theorem turn (ok : Consistent start xs limit rays picks)
    (seen : Visit start xs s ⟨z::tail,done,tested,picked⟩) :
    ∃ t sites spent k, let nextQ := Phase.next (action z) tail done sites tested picked spent
      body.Runs s t k limit ∧ Visit start xs t nextQ ∧
      rank nextQ.todo < rank (z::tail) + 10 * selections (action z) sites ∧
      (k+2-C_slice*spent) + held nextQ ≤ held ⟨z::tail,done,tested,picked⟩ + unscaled := by
  obtain ⟨peak,ptr,p,q,l,r,w,data⟩ := ok.live seen
  have first := setup_runs ptr (show s.heap.lookup z.addr = _ from data.site)
  have head : (current s z).reg (port 0) = .ptr z.addr := data.cur
  obtain ⟨u,pop,call⟩ := dispatch_at head data
  obtain ⟨a,k,sites,spent,go,out,fee⟩ := forwardBranch_runs pop (data.localData u pop)
  have arr : Arrived (current s z) a z sites spent (k+83) :=
    ⟨call forwardBranch (Nat.le_add_right ..) go,u,p,q,l,r,w,pop,out⟩
  have readable : Readable a := by
    by_cases blank : saved (current s z) (arg 2) = .nil
    · exact arr.readable blank
    exact ok.pending seen blank arr
  obtain ⟨t,last,bank⟩ := readable.run arr.bank.1
  have step : forwardBody.Runs (current s z) t (k+83+1+9) limit :=
    (Routine.seq_runs (port 27) arr.run last).mono le_rfl (max_le peak (arr.run.output_size.trans peak))
  refine ⟨t,sites,spent,_,(Routine.seq_runs (port 27) first step).mono le_rfl
    (max_le ((Nat.le_add_right ..).trans peak) le_rfl),.step seen arr last bank,?_⟩
  obtain ⟨v,res⟩ := out.output
  have change_ := progress res
  have drop : rank (pending (action z) sites) < weight z + 10 * selections (action z) sites := by
    by_contra! le
    have h := Nat.mul_le_mul_left Phase.rate le
    rw [Nat.mul_add] at h
    omega
  have parts : archiveReserve (pending (action z) sites) + archiveReserve (stored (action z) sites) =
      archiveReserve sites := by
    unfold pending stored;split <;> simp [archiveReserve]
  have add (a b : List SiteData) : rank (a ++ b) = rank a + rank b := by simp [rank]
  have cons : archiveReserve (z::tail) = siteReserve z + archiveReserve tail := rfl
  have count : rank (z::tail) = weight z + rank tail := rfl
  have small := small_fee (action z)
  simp only [held,Phase.next]
  rw [add,count,archive_append,archive_append,cons]
  constructor
  · rw [Nat.add_right_comm (weight z)]
    exact Nat.add_lt_add_right drop _
  refine charge (q:=archiveReserve tail) parts small fee ?_ (archiveReserve done)
  by_cases zero : spent = 0
  · exact .inl (by rw [zero,Nat.mul_zero])
  exact .inr (ray_reserve res zero)

end Mixed

end DCH.Unified.Merger.TwoPhaseEngine

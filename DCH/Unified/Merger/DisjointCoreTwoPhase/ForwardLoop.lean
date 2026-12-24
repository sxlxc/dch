module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ForwardReach
public import DCH.Unified.Merger.DisjointCoreTwoPhase.StageCosts
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReleaseTrace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open Dispatch DCH.Unified.JoinDelete
open scoped Classical

namespace Phase
variable {start s : State} {xs tail done : List SiteData} {z : SiteData}
    {tested picked rays picks limit : ℕ} {b : Queue}

def forwardRate := rate + 62
def forwardPrice := forwardRate * 10 + extra_core
def forwardBalance (b : Queue) :=
  archiveReserve b.todo + archiveReserve b.done + forwardRate * rank b.todo

theorem advance (ok : ForwardValid start xs limit rays picks)
    (seen : ForwardReach start xs s ⟨z::tail,done,tested,picked⟩) :
    ∃ t sites spent k, forwardBody.Runs s t k limit ∧
      ForwardReach start xs t (next (action z) tail done sites tested picked spent) ∧
      k + 3 + forwardBalance (next (action z) tail done sites tested picked spent) +
        extra_core * selections (action z) sites ≤
        forwardBalance ⟨z::tail,done,tested,picked⟩ + C_slice*spent +
          forwardPrice * selections (action z) sites := by
  obtain ⟨peak,ptr,p,q,l,r,w,data⟩ := ok.live seen
  obtain ⟨u,pop,call⟩ := dispatch_at ptr data
  obtain ⟨a,k,sites,spent,go,out,fee⟩ := forwardBranch_runs pop (data.localData u pop)
  have arr : Arrived s a z sites spent (k+83) :=
    ⟨call forwardBranch (Nat.le_add_right ..) go,u,p,q,l,r,w,pop,out⟩
  have readable : Readable a := by
    by_cases blank : saved s (arg 2) = .nil
    · exact arr.readable blank
    exact ok.pending seen blank arr
  obtain ⟨t,last,bank⟩ := readable.run arr.bank.1
  refine ⟨t,sites,spent,_,(Routine.seq_runs (port 27) arr.run last).mono le_rfl
    (max_le peak (arr.run.output_size.trans peak)),.step seen arr last bank,?_⟩
  obtain ⟨v,res⟩ := out.output
  have change_ := progress res
  have drop : rank (pending (action z) sites) < weight z + 10 * selections (action z) sites := by
    by_contra! le
    have h := Nat.mul_le_mul_left rate le
    rw [Nat.mul_add] at h
    omega
  have parts : archiveReserve (pending (action z) sites) + archiveReserve (stored (action z) sites) =
      archiveReserve sites := by
    unfold pending stored;split <;> simp [archiveReserve]
  have add (a b : List SiteData) : rank (a ++ b) = rank a + rank b := by simp [rank]
  have cons : archiveReserve (z::tail) = siteReserve z + archiveReserve tail := rfl
  have count : rank (z::tail) = weight z + rank tail := rfl
  simp only [forwardBalance,next,archive_append,add,cons,count,forwardPrice,forwardRate,
    Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  omega

def budget (b : Queue) (rays picks : ℕ) :=
  forwardBalance b + C_slice*(rays-b.tested) + forwardPrice*(picks-b.picked) + extra_core*b.picked

theorem forwardLoop (ok : ForwardValid start xs limit rays picks) (seen : ForwardReach start xs s b) :
    ∃ t result k, phaseOneRoutine.Runs s t k limit ∧ ForwardReach start xs t result ∧
      result.todo = [] ∧ t.reg (port 0) = .nil ∧ saved t (arg 2) = .nil ∧
      k + budget result rays picks ≤ budget b rays picks + 1 := by
  generalize hn : budget b rays picks = n
  induction n using Nat.strong_induction_on generalizing s b with
  | h n ih =>
  have zero : s.reg (slot (arg 9)) = .nil := seen.registers.zero ok.zero
  obtain ⟨size,ta,pa⟩ := ok.cap seen
  rcases b with ⟨_|⟨z,tail⟩,done,tested,picked⟩
  · obtain ⟨stop,empty⟩ := ok.empty seen
    exact ⟨s,_,1,(whileNeq_done (stop.trans zero.symm)).mono le_rfl size,seen,rfl,stop,empty,by omega⟩
  have ptr := (ok.live seen).2.1
  obtain ⟨t,sites,spent,k,go,reach,fee⟩ := advance ok seen
  obtain ⟨sz,a,b⟩ := ok.cap reach
  have pay : k + 3 + budget (next (action z) tail done sites tested picked spent) rays picks ≤ n := by
    rw [← hn]
    simp only [budget,next,Nat.mul_sub,Nat.mul_add] at a b fee ⊢
    have x := Nat.mul_le_mul_left C_slice a
    have y := Nat.mul_le_mul_left forwardPrice b
    rw [Nat.mul_add] at x y
    omega
  have less : budget (next (action z) tail done sites tested picked spent) rays picks < n := by omega
  obtain ⟨v,result,j,run,last,emp,head,nil,paid⟩ := ih _ less reach rfl
  have ne : s.reg (port 0) ≠ s.reg (slot (arg 9)) := by rw [ptr,zero];simp
  exact ⟨v,result,_,(whileNeq_step ne go run).mono le_rfl (by omega),last,emp,head,nil,by omega⟩

end Phase

open Phase

theorem phaseOneRoutine_runs {s : State} {xs : List SiteData} {limit rays picks : ℕ}
    (ok : ForwardValid s xs limit rays picks) :
    ∃ t b k, phaseOneRoutine.Runs s t k limit ∧ Hardware.Audited phaseOneRoutine s t k limit ∧
      ForwardReach s xs t b ∧ b.todo = [] ∧ t.reg (port 0) = .nil ∧ saved t (arg 2) = .nil ∧
      b.tested ≤ rays ∧ b.picked ≤ picks ∧
      k + archiveReserve b.done + extra_core * b.picked ≤
        archiveReserve xs + C_tp * (1 + xs.length + b.tested + b.picked) := by
  obtain ⟨t,b,k,go,seen,emp,head,nil,pay⟩ := forwardLoop ok .base
  obtain ⟨_,ta,pa⟩ := ok.cap seen
  refine ⟨t,b,k,go,Hardware.audited go,seen,emp,head,nil,ta,pa,?_⟩
  have a := Nat.mul_le_mul_left forwardRate (rank_le xs)
  have m := Nat.mul_le_mul_right xs.length (show forwardRate*5 ≤ C_tp by
    unfold forwardRate C_tp pickPrice rate;omega)
  have x := Nat.mul_le_mul_right b.tested (show C_slice ≤ C_tp by unfold C_tp;omega)
  have y := Nat.mul_le_mul_right b.picked (show forwardPrice ≤ C_tp by
    unfold forwardPrice forwardRate C_tp pickPrice rate;omega)
  have one : 1 ≤ C_tp := by unfold C_tp;omega
  have h := Nat.mul_le_mul_left C_slice ta
  have l := Nat.mul_le_mul_left forwardPrice pa
  simp only [budget,forwardBalance,emp,input,Nat.mul_sub,Nat.sub_zero,Nat.mul_zero,
    Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at pay m ⊢
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase

module

public import DCH.Hull.ChartEpochTicketRecoveryPhysical
import Mathlib.Tactic

/-! The same physical removal routine covers a second deletion of a
restored point, a new postponement and arbitrary recursive cleanup. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open Slot.Primary.Grove (original Archived Postponed tombstones)
open Parametric.Outer Kinetic.Tournament
open TicketTree (Wide)
open TicketTree.Flags (Status flags)
open Merger.Physical.BridgeCode (Script Atom assign load)
namespace Restoration
variable {past : Archived rep j} {R : Finset Point} {ps : List Point}
variable {u v z : Machine} {status : Point → Status} {w : Word}

open Mixed.Forest (unitPrice)
def remove := removeWith loggedErase
def allowance (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  price rates hs j+inspectTime j

set_option maxRecDepth 6000 in
set_option maxHeartbeats 850000 in
theorem Ready.erase (rates : Rates) (big : 256≤j) (old : Ready u frame past a cap fee R n)
    (arg : Given u p) (live : p∈a.data.live ∪ R)
    (lim : n+(pendingPoints a past).card+1≤2^(j+1))
    (room : Within j (a.data.count+R.card)) :
    ∃v w,∃b : State hs baseHeap j,∃m q future U l,
      remove.Runs u v w (u.size+w) ∧ Ready v frame future b m q U l ∧
      b.data.live ∪ U=(a.data.live ∪ R).erase p ∧ b.data.count+U.card≤a.data.count+R.card ∧
      l+(pendingPoints b future).card≤n+(pendingPoints a past).card+2 ∧
      w+credit rates b q future U≤credit rates a fee past R+allowance rates hs j := by
  obtain ⟨v,i,scan,input,found,one,word⟩ := gate_runs old.2 arg (by omega)
  by_cases mem : p∈R
  · have test : restored.target v=some true := by
      simp [restored,Comparison.target,one,word,flags,mem,TicketTree.Flags.encode]
    obtain ⟨z,run,_,after⟩ := found.marked .stale
    have pending := old.1 mem
    have miss := (pending_iff.mp pending).1
    rw [suspend_one _ _ pending] at after
    refine ⟨z,_,a,cap,fee,past,R.erase p,n+1,gate_path loggedErase scan test run,
      ⟨(Finset.erase_subset ..).trans old.1,after⟩,?_,?_,by omega,?_⟩
    · ext x
      simp only [Finset.mem_union,Finset.mem_erase]
      by_cases eq : x=p
      · subst x;simp [miss]
      simp [eq]
    · exact Nat.add_le_add_left (Finset.card_erase_le ..) _
    have le := Nat.mul_le_mul_left (deposit rates hs j) (show (R.erase p).card≤R.card from Finset.card_erase_le)
    unfold credit allowance price
    omega
  have yes := (Finset.mem_union.mp live).resolve_right mem
  have off : p∉pendingPoints a past := fun h => (pending_iff.mp h).1 yes
  have test : restored.target v=some false := by
    simp [restored,Comparison.target,one,word,flags,mem,off,TicketTree.Flags.encode]
  obtain ⟨z,w,b,m,q,future,U,l,go,ready,live_,count_,left,paid⟩ :=
    real_runs rates big found input yes one room old.1 (by omega)
  refine ⟨z,_,b,m,q,future,U,l,gate_path loggedErase scan test go,ready,live_,count_.le,by omega,?_⟩
  unfold allowance price
  omega

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

module

public import DCH.Hull.ChartEpochTicketRecoveryDispatch
import Mathlib.Tactic

/-! Clear each extracted flag once. Only logically restored coordinates
cause a physical insertion, paid for by the stored insertion charge. -/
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

open Slot.Primary.Grove.Cleanup (Log)
open Merger.Physical.BridgeCode renaming ops → instructions
variable {xs : List Point} {row : Fin 6 → Word}
set_option maxRecDepth 6000

set_option maxHeartbeats 900000 in
theorem step (rates : Rates) (big : 256≤j)
    (old : Indexed u h past a cap fee (flags (Insert.insert p T) R) n)
    (lim : n≤2^(j+1)) (null : zeroed u) (acc : Stack frame h (cursor u) (p::ps))
    (room : Within j (a.data.count+R.card))
    (new_ : p∉a.data.live) (off : p∉pendingPoints a past) (once : p∉T) :
    nullTest.target u=some false ∧
    ∃v k w,∃b : State hs baseHeap j,∃m q future,
      body.Runs u v w (u.size+w) ∧
      Indexed v k future b m q (flags T (R.erase p)) (n+1) ∧
      zeroed v ∧ Stack frame k (cursor v) ps ∧
      b.data.live ∪ (R.erase p)=a.data.live ∪ R ∧
      b.data.count+(R.erase p).card=a.data.count+R.card ∧
      b.data.live⊆Insert.insert p a.data.live ∧ pendingPoints b future=pendingPoints a past ∧
      w+credit rates b q future (R.erase p)≤credit rates a fee past R+probeTime j+20 := by
  obtain ⟨test,v,k,i,scan,found,zero,tail,arg,ptr,word⟩ := take_runs old lim null acc
  obtain ⟨y,clear,kept,after⟩ := found.marked .absent
  rw [clear_one,Finset.erase_insert once] at after
  have stay : Stack frame k (cursor y) ps := by rw [kept.cursor];exact tail
  have bound : zeroed y := kept.zeroed zero
  refine ⟨test,?_⟩
  by_cases mem : p∈R
  · have check : stale.target v=some false := by
      simp [stale,Comparison.target,ptr,word,flags,mem,TicketTree.Flags.encode]
    have card := Finset.card_erase_add_one mem
    have lim' := room.weaken (m:=a.data.count+1) (by omega)
    obtain ⟨z,m,w,q,future,run,safe,ready,eq,paid⟩ :=
      after.actual rates big (kept.given arg) new_ lim'.1 (.inr lim'.2) off
    have right := a.add_ok p big lim'.1 new_ base_mono
    refine ⟨z,k,_,_,m,q,future,act scan check (Routine.seq_runs 0 clear run),ready,
      (safe 2).trans bound,?_,?_,?_,?_,eq,?_⟩
    · rw [show cursor z=cursor y from safe 0];exact stay
    · rw [right.2.1,Finset.insert_union,←Finset.union_insert,Finset.insert_erase mem]
    · rw [right.1];omega
    · rw [right.2.1]
    unfold credit
    rw [eq,←card,Nat.mul_succ]
    omega
  have check : stale.target v=some true := by
    simp [stale,Comparison.target,ptr,word,flags,mem,TicketTree.Flags.encode]
  rw [Finset.erase_eq_of_notMem mem] at after ⊢
  exact ⟨y,k,_,a,cap,fee,past,act scan check clear,after,bound,stay,rfl,rfl,
    Finset.subset_insert ..,rfl,by omega⟩

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

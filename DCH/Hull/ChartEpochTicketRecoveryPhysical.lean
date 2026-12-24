module

public import DCH.Hull.ChartEpochTicketRecoveryAfter
public import DCH.Hull.ChartEpochTicketLogErase
import Mathlib.Tactic

/-! A physical deletion returns the exact removed set on the same heap.
The flag for the input remains addressable, even after the registry update. -/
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

open Mixed.Forest (unitPrice)

theorem erase_log (rates : Rates) (big : 256≤j)
    (old : Indexed u frame past a cap fee status n (some p))
    (arg : Given u p) (live : p∈a.data.live)
    (small : DeferredEdits.Small j a.data.count) :
    let b := (a.erase p big live).ret
    ∃v m w q future,(loggedErase.bank 49).Runs u v w (u.size+w) ∧
      Indexed v frame future b m q status n (some p) ∧
      v.reg (scratch 1)=u.reg (scratch 1) ∧
      Removed v (pendingPoints a past) (pendingPoints b future) p ∧
      w+rates.cleanCredit b q (2*rankBudget j) future≤
        rates.cleanCredit a fee (2*rankBudget j) past+unitPrice rates hs j+inspectTime j := by
  obtain ⟨i,width_,limit⟩ := small
  have short := (Balance.width a big p live width_).trans_lt limit
  have max_ := (Balance.weight_width a big p live width_).trans limit.le
  obtain ⟨h,sep,chart,flags_⟩ := old
  change TicketTree.Flags.Ready h (dict u) status n p at flags_
  obtain ⟨t,m,w,q,future,tag,ps,run,next,_,nd,mem,branch,paid⟩ :=
    chart.logged_paid rates big (p:=p) ⟨arg.1,arg.2⟩ live short max_ (cursor u)
  refine ⟨result u t tag,m,w,q,future,result_runs (u:=u) run,
    result_index flags_ sep next tag,result_word t tag u 0,?_,?_⟩
  · unfold Removed
    rw [result_cursor]
    split at branch
    · exact .inr ⟨ps,branch.1,nd,mem,branch.2⟩
    · exact .inl ⟨branch.1,branch.2.2⟩
  have fee_ := DeferredEdits.clean_price rates hs big
  omega

set_option maxHeartbeats 750000 in
theorem real_runs (rates : Rates) (big : 256≤j)
    (old : Indexed u frame past a cap fee (flags (pendingPoints a past) R) n (some p))
    (arg : Given u p) (live : p∈a.data.live) (one : u.reg (scratch 1)=.scalar 1)
    (room : Within j (a.data.count+R.card)) (sub : R⊆pendingPoints a past)
    (lim : n+(pendingPoints a past).card≤2^(j+1)) :
    ∃v w,∃b : State hs baseHeap j,∃m q future U l,
      (realErase loggedErase).Runs u v w (u.size+w) ∧ Ready v frame future b m q U l ∧
      b.data.live ∪ U=(a.data.live ∪ R).erase p ∧ b.data.count+U.card=a.data.count+R.card ∧
      l+(pendingPoints b future).card≤n+(pendingPoints a past).card+1 ∧
      w+credit rates b q future U≤credit rates a fee past R+unitPrice rates hs j+
        inspectTime j+probeTime j+111 := by
  let b := (a.erase p big live).ret
  have right := a.erase_ok p big live base_mono
  have current : b.data.live=a.data.live.erase p := right.2.1
  have count_ : b.data.count=a.data.count := right.1
  have off : p∉pendingPoints a past := fun h => (pending_iff.mp h).1 live
  have miss : p∉R := fun h => off (sub h)
  have outside (x) (hx : x∈pendingPoints a past) : x∉b.data.live := by
    rw [current];exact fun mem => (pending_iff.mp hx).1 (Finset.mem_erase.mp mem).2
  obtain ⟨v,m,w,q,future,log_,next,kept,status_,bill⟩ :=
    erase_log rates big old arg live (room.weaken (Nat.le_add_right ..)).2
  obtain ⟨z,t,d,M,F,end_,U,l,replay_,ready,live_,count,left,paid⟩ :=
    finish_runs rates big (a:=b) next (kept.trans one) status_ lim
      (by rw [count_];exact room) sub off outside
  refine ⟨z,_,d,M,F,end_,U,l,(Routine.seq_runs 0 log_ replay_).peak_by_time,ready,?_,?_,left,?_⟩
  · rw [live_,current]
    ext x
    simp only [Finset.mem_union,Finset.mem_erase]
    by_cases eq : x=p
    · subst x;simp [miss]
    simp [eq]
  · rw [count,count_]
  have eq : credit rates a fee past R=rates.cleanCredit a fee (2*rankBudget j) past+
      reserve rates hs j (pendingPoints a past) R := by unfold credit reserve;omega
  rw [eq]
  dsimp only [b] at paid
  omega

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

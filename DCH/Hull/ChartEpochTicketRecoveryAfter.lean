module

public import DCH.Hull.ChartEpochTicketRecoveryGate
import Mathlib.Tactic

/-! Relate the status word to the pending set just after a deletion.
For a visible deletion, the removed points pay for replay from their log credits. -/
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

def Removed (u : Machine) (T U : Finset Point) (p : Point) :=
  (cursor u=.scalar 1 ∧ U=Insert.insert p T) ∨
    ∃ps,Log u.heap (cursor u) ps ∧ ps.Nodup ∧ ps.toFinset=T \ U ∧ U=T \ ps.toFinset

def reserve (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) (T R : Finset Point) :=
  (probeTime j+100)*T.card+deposit rates hs j*R.card

theorem card_split {U : Finset Point} (nd : ps.Nodup)
    (pieces : ps.toFinset=T \ U) (left : U=T \ ps.toFinset) :
    U.card+ps.length=T.card := by
  have sub : U⊆T := by rw [left];exact Finset.sdiff_subset
  have eq := Finset.card_sdiff_add_card_eq_card sub
  rw [←pieces,List.toFinset_card_of_nodup nd] at eq
  omega

theorem postpone (T R : Finset Point) (p : Point) (absent : p∉R) :
    Function.update (flags T R) p Status.stale=flags (Insert.insert p T) R := by
  funext x
  by_cases eq : x=p
  · subst x;simp [flags,absent]
  simp [flags,eq]

theorem visible_cost {a b c d x y : ℕ} (part : a+b=c)
    (paid : x≤
      d+(probeTime j+100)*a+y+(probeTime j+40)*b+10) :
    x≤d+((probeTime j+100)*c+y)+10 := by
  rw [←part,Nat.mul_add,Nat.add_mul (probeTime j) 100 b]
  rw [Nat.add_mul (probeTime j) 40 b] at paid
  omega

set_option maxHeartbeats 800000 in
theorem finish_runs (rates : Rates) (big : 256≤j)
    (old : Indexed u frame past a cap fee (flags T R) n (some p))
    (one : u.reg (scratch 1)=.scalar 1) (rem : Removed u T (pendingPoints a past) p)
    (lim : n+T.card≤2^(j+1)) (room : Within j (a.data.count+R.card))
    (sub : R⊆T) (off : p∉T) (outside : ∀p∈T,p∉a.data.live) :
    ∃v w,∃b : State hs baseHeap j,∃m q future U l,
      finishLog.Runs u v w (u.size+w) ∧ Ready v frame future b m q U l ∧
      b.data.live ∪ U=a.data.live ∪ R ∧ b.data.count+U.card=a.data.count+R.card ∧
      l+(pendingPoints b future).card≤n+T.card+1 ∧
      w+credit rates b q future U≤rates.cleanCredit a fee (2*rankBudget j) past+
        reserve rates hs j T R+probeTime j+110 := by
  rcases rem with ⟨tag,more⟩|⟨ps,log_,unique,left,part⟩
  · have test : hidden.target u=some true := by
      unfold cursor at tag
      simp [hidden,Comparison.target,one,tag]
    obtain ⟨v,step_,_,next⟩ := old.marked .stale
    have run := Routine.branch_runs (P:=mark .stale) (Q:=replay) test step_
    rw [postpone _ _ _ (fun h => off (sub h)),←more] at next
    refine ⟨v,5,a,cap,fee,past,R,n,run.peak_by_time,⟨?_,next⟩,rfl,rfl,?_,?_⟩
    · rw [more];exact sub.trans (Finset.subset_insert ..)
    · rw [more,Finset.card_insert_of_notMem off];omega
    unfold credit reserve
    rw [more,Finset.card_insert_of_notMem off,Nat.mul_succ]
    omega
  have split := card_split unique left part
  obtain ⟨v,w,b,m,q,future,U,go,next,live_,cnt,eq,paid⟩ :=
    replay_runs rates big old.forget (by omega) log_ room sub unique left part outside
  have run := Routine.branch_runs (P:=mark .stale) (Q:=replay) (log_test one log_) go
  refine ⟨v,w+1,b,m,q,future,U,_,run.peak_by_time,next,live_,cnt,?_,?_⟩
  · rw [eq];omega
  have bound := visible_cost (j:=j) (d:=rates.cleanCredit a fee (2*rankBudget j) past)
    (y:=deposit rates hs j*R.card) split paid
  unfold reserve
  omega

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

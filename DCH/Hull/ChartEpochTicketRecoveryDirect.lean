module

public import DCH.Hull.ChartEpochTicketRecoveryIndex
import Mathlib.Tactic

/-! An ordinary insertion does not change the set of pending coordinates,
even if it combines several archives. The separate flag table survives the call. -/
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

open Mixed.Forest (Fits)
open DeferredEdits

def deposit (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  rates.insertBudget hs*(j+1)

def actual : Code := stampAdd.bank 50

theorem direct (rates : Rates) (big : 256≤j)
    (old : StampedChart hs j s frame past a cap fee)
    (arg : Argument s p) (fresh : p∉a.data.live) (room : a.data.count+1≤2^(j+1))
    (few : Fits j (a.data.live.card+1) (a.data.count+1)) (absent : p∉pendingPoints a past) :
    let b := (a.add p big room fresh).ret
    ∃t m w q future,stampAdd.Runs s t w (s.size+w) ∧
      StampedChart hs j t frame future b m q ∧ pendingPoints b future=pendingPoints a past ∧
      w+rates.cleanCredit b q (2*rankBudget j) future≤
        rates.cleanCredit a fee (2*rankBudget j) past+deposit rates hs j := by
  unfold deposit
  have short := few.short big a p room fresh
  have new_ := (within_of_pending (Finset.Subset.refl _)).absent fresh absent
  by_cases cold : outstanding a past=0
  · obtain ⟨t,m,w,q,run,next,_,paid⟩ := (old.restore cold).expand_queue
      rates p big room fresh arg short
    refine ⟨t,m,w,q,_,run.peak_by_time,next,?_,?_⟩
    · have x := Finset.card_eq_zero.mp ((pending_count (chart_projection old)).trans cold)
      have y := Finset.card_eq_zero.mp ((pending_count (chart_projection next)).trans (outstanding_original _))
      exact y.trans x.symm
    simp only [Rates.cleanCredit,outstanding_original,cold,Nat.zero_mul,Nat.add_zero]
    omega
  have mark : ∃h c f A,Stamped a s h c f A past := by
    cases old with
    | initial _ _ eq => exact (cold (by rw [eq,outstanding_original])).elim
    | live _ _ active _ => exact ⟨_,_,_,_,active⟩
  obtain ⟨h,c,f,A,mark⟩ := mark
  obtain ⟨t,m,w,q,run,next,_,paid⟩ := old.expand_archived
    rates p big room fresh arg short new_
  have eq := kept_pending mark new_ big room fresh
  refine ⟨t,m,w,q,_,run.peak_by_time,next,eq,?_⟩
  dsimp only [Rates.cleanCredit]
  rw [←pending_count (chart_projection next),eq,pending_count mark.history]
  omega

set_option maxRecDepth 6000

def carried (u : Machine) : Fin 50 → Word := Store.extra (R:=depth) (K:=50) u

theorem packed (u : Machine) : (work u).extend (carried u)=u :=
  Store.extend_base (R:=depth) (K:=50) u

theorem recovered (t : Work 105) (u : Machine) : work (t.extend (carried u))=t :=
  Store.base_extend t (carried u)

theorem upper (t : Work 105) (u : Machine) (i : Fin 50) :
    (t.extend (carried u)).reg (Fin.natAdd depth i)=u.reg (Fin.natAdd depth i) := by
  simp [Store.extend,carried,Store.extra]

theorem carry_cursor (t : Work 105) (u : Machine) : cursor (t.extend (carried u))=cursor u :=
  upper t u 0

theorem carry_table (t : Work 105) (u : Machine) :
    TicketTree.Flags.Keeps (dict u) (dict (t.extend (carried u))) :=
  ⟨upper t u 26,upper t u 42,upper t u 43⟩

theorem Indexed.actual (rates : Rates) (big : 256≤j)
    (old : Indexed u frame past a cap fee status n)
    (arg : Given u p) (fresh : p∉a.data.live) (room : a.data.count+1≤2^(j+1))
    (few : Fits j (a.data.live.card+1) (a.data.count+1)) (absent : p∉pendingPoints a past) :
    let b := (a.add p big room fresh).ret
    ∃v m w q future,Restoration.actual.Runs u v w (u.size+w) ∧ (∀i : Fin 50,v.reg (Fin.natAdd depth i)=u.reg (Fin.natAdd depth i)) ∧
      Indexed v frame future b m q status n ∧ pendingPoints b future=pendingPoints a past ∧
      w+rates.cleanCredit b q (2*rankBudget j) future≤
        rates.cleanCredit a fee (2*rankBudget j) past+deposit rates hs j := by
  obtain ⟨h,dis,chart,ok⟩ := old
  change TicketTree.Flags.State h (dict u) status n at ok
  have x : Argument (work u) p := ⟨arg.1,arg.2⟩
  obtain ⟨t,m,w,q,future,run,next,eq,paid⟩ := direct rates big chart x fresh room few absent
  have go := stampAdd.bank_runs (carried u) run
  rw [packed] at go
  refine ⟨_,m,w,q,future,go,upper t u,⟨h,dis,?_,ok.transfer (carry_table t u)⟩,eq,paid⟩
  rw [recovered];exact next

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

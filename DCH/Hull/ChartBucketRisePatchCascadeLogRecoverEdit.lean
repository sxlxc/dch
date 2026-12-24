module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverRead
public import DCH.Hull.ChartBucketRisePatchTicketInput
import Mathlib.Tactic

/-! Charge real and deferred updates under pure rank and weight bounds. -/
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


namespace Mutable
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Buckets.Renew.JournalAdapter.InPlace (degreeLane)
open Buckets.Renew.JournalAdapter.InPlace.Unified (Available Accepts command_runs)
variable {keep : BlockImage j → Prop} {N : ℕ}
local notation "IP" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published
local notation "amount" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.amount
local notation "capacity" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.capacity

variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}


open Slot.Primary
open Grove (Archived ArchivedForest)
open Grove.Cleanup (time space Bill)
variable {past : Archived rep j} {big : 256≤j} {live : p∈a.data.live}


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
variable {wide : WideStore 105} {tag : Word}
open Grove.Cleanup (Log perPath)

open Merger.Physical.BridgeCode (Atom)

open Merger.Physical.BridgeCode (Script assign load)
open Parametric.Outer Kinetic.Tournament
open TicketTree.Flags (Status flags)
open Grove (original Postponed tombstones)
open JournalAdapter.InPlace.Expanded (W)
namespace Recover
variable {R T : Finset Point} {ps : List Point}
set_option maxRecDepth 6000
open Restoration (revive_one clear_one suspend_one)
variable {u v z : Machine} {status : Point → Status} {w : Word}

open LowHistory (Request issued)
variable {d₀ : Bool} {xs : List Request} {count : ℕ}

def edit (d : Bool) : Code := if d then remove else add

def tariff (rates : Clocks) (hs : Merger.Spec ops rep φ C) (j : ℕ) (d : Bool) :=
  if d then allowance rates hs j else insertPrice rates hs j

def bill (rates : Clocks) (hs : Merger.Spec ops rep φ C) (j : ℕ) : List Request → ℕ
  | [] => 0
  | (d,_)::xs => tariff rates hs j d+bill rates hs j xs

open Restoration (edits_mono issued_floor)

/-- A physical deletion only needs the weight ceiling used by the deferred cleanup credit.
The local catalog edit is independent of the length of the visible chain. -/
def Load (j count : ℕ) (d : Bool) :=
  d=true → MassBound j count

theorem Load.weaken (ok : Load j n d₀) (under : count≤n) : Load j count d₀ := by
  intro del
  rcases ok del with small|⟨k,lt,pow⟩
  · exact .inl (under.trans small)
  exact .inr ⟨k,under.trans_lt lt,pow⟩

def Legal (j : ℕ) (S : Finset Point) (count : ℕ) : List Request → Prop
  | [] => True
  | (d,p)::xs => (editOp d p).legal S ∧ Load j count d ∧
    Legal j ((editOp d p).apply S) (editsCount d count) xs

theorem Ready.edit_runs (rates : Clocks) (big : 256≤j) (old : Ready u frame past a fee R n)
    (legal : (editOp d₀ p).legal (a.data.live ∪ R))
    (load_ : Load j (a.data.count+R.card) d₀)
    (lim : n+(pendingPoints a past).card+1≤2^(j+1))
    (room : Within j (editsCount d₀ (a.data.count+R.card))) :
    ∃v w,∃b : State hs baseHeap j,∃q future U l,
      (edit d₀).Runs (enter u p) v w (u.size+w) ∧ Ready v frame future b q U l ∧
      b.data.live ∪ U=(editOp d₀ p).apply (a.data.live ∪ R) ∧
      b.data.count+U.card≤editsCount d₀ (a.data.count+R.card) ∧
      l+(pendingPoints b future).card≤n+(pendingPoints a past).card+2 ∧
      w+credit rates b q future U≤credit rates a fee past R+tariff rates hs j d₀ := by
  have now := old.entered p
  cases d₀ with
  | false =>
    obtain ⟨v,w,b,q,future,U,go,next,live_,cnt,eq,paid⟩ :=
      now.insert rates big (argument u p) legal (by omega) room
    refine ⟨v,w,b,q,future,U,n+1,go,next,live_,cnt.le,?_,paid⟩
    rw [eq];omega
  | true =>
    apply now.erase rates big (argument u p) legal _ lim room
    intro live _ _
    exact massBound_weight a p live big (load_.weaken (Nat.le_add_right a.data.count R.card) rfl)

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

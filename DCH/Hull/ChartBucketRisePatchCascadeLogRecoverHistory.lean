module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverCalls
import Mathlib.Tactic

/-! Execute a sequence of edits and queries with arbitrary reuse of deleted keys. -/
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

open LowHistory (Request)
open Mixed.Forest.Session (Action)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {actions : List Action} {time peak count : ℕ}

open Restoration (edits_mono issued_floor)
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem execute (rates : Clocks) (big : 256≤j)
    (old : Ready u frame past a fee R n)
    (legal : Legal j (a.data.live ∪ R) count (Mixed.Forest.Session.updates actions))
    (enough : a.data.count+R.card≤count)
    (room : Within j (LowHistory.issued count (Mixed.Forest.Session.updates actions)))
    (lim : n+(pendingPoints a past).card+2*(Mixed.Forest.Session.updates actions).length≤2^(j+1)) :
    ∃v w,∃b : State hs baseHeap j,∃q future U l,
      Calls j (u.size+w+pathTime j) (a.data.live ∪ R) u v w actions ∧
      Ready v frame future b q U l ∧
      b.data.live ∪ U=LowHistory.result (a.data.live ∪ R) (Mixed.Forest.Session.updates actions) ∧
      b.data.count+U.card≤ LowHistory.issued count (Mixed.Forest.Session.updates actions) ∧
      l+(pendingPoints b future).card≤n+(pendingPoints a past).card+2*(Mixed.Forest.Session.updates actions).length ∧
      w+credit rates b q future U≤credit rates a fee past R+bill rates hs j (Mixed.Forest.Session.updates actions) := by
  induction actions generalizing u a fee R past n count with
  | nil =>
    exact ⟨u,0,a,fee,past,R,n,.done (Nat.le_add_right ..),old,rfl,enough,
      by simp [Mixed.Forest.Session.updates],by simp [Mixed.Forest.Session.updates,bill]⟩
  | cons cmd xs ih =>
    cases cmd with
    | update d p =>
      rw [Mixed.Forest.Session.updates,Legal] at legal
      rw [Mixed.Forest.Session.updates,LowHistory.issued] at room
      rw [Mixed.Forest.Session.updates,List.length_cons] at lim
      obtain ⟨v,m,b,y,arch,T,l,go,next,live_,cnt,left,paid⟩ :=
        old.edit_runs (d₀:=d) rates big legal.1 (legal.2.1.weaken enough) (by omega)
          (room.weaken ((edits_mono d enough).trans (issued_floor _ _)))
      obtain ⟨z,w,c,g,future,U,i,seq,last,eq,num,peak,bill⟩ := ih next
        (by rw [live_];exact legal.2.2) (cnt.trans (edits_mono d enough)) room (by omega)
      rw [live_] at seq eq
      refine ⟨z,m+w,c,g,future,U,i,.update (go.mono le_rfl ?_) (seq.enlarge ?_),
        last,eq,num,?_,?_⟩
      · omega
      · have le := go.output_size
        omega
      · rw [Mixed.Forest.Session.updates,List.length_cons];omega
      · rw [Mixed.Forest.Session.updates,Recover.bill];omega
    | vertical q =>
      obtain ⟨v,ans,go,heap,reply,ok,ready⟩ := old.vertical big q
      obtain ⟨z,w,b,g,future,T,l,seq,last,eq,num,peak,bill⟩ :=
        ih ready legal enough room lim
      rw [show v.size=u.size from congrArg (fun h : Rows 6 => h.keys.card) heap] at seq
      exact ⟨z,w,b,g,future,T,l,.vertical q (go.mono le_rfl (by omega)) heap reply ok seq,
        last,eq,num,peak,bill⟩
    | contact p =>
      obtain ⟨v,ans,go,heap,reply,ok,ready⟩ := old.contact big p
      obtain ⟨z,w,b,g,future,T,l,seq,last,eq,num,peak,bill⟩ :=
        ih ready legal enough room lim
      rw [show v.size=u.size from congrArg (fun h : Rows 6 => h.keys.card) heap] at seq
      exact ⟨z,w,b,g,future,T,l,.contact p (go.mono le_rfl (by omega)) heap reply ok seq,
        last,eq,num,peak,bill⟩

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

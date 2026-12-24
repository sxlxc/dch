module

public import DCH.Hull.ChartBucketRisePatchCascadeLogDispatch
import Mathlib.Tactic

/-! The marked editor reports the exact change in pending points. A hidden point becomes pending, a visible leaf has an empty log, and an internal deletion returns the list actually reclaimed. -/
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
  {more : BlockImage j → Prop}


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

def Notice (h : Rows 6) (status : Word) (prior next : Finset Point) (p : Point) :=
  (status=.scalar 1 ∧ next=Insert.insert p prior) ∨
    ∃ps,Log h status ps ∧ ps.Nodup ∧ ps.toFinset=prior \ next ∧ next=prior \ ps.toFinset

private theorem removal_price {x y fee t w j m l k : ℕ}
    (paid : w+y≤x+fee)
    (front : t≤Epoch.Registry.rate*(j+1)+8*j+157)
    (delta : m≤l+1) :
    t+1+w+(y+m*k)≤x+l*k+(fee+(Epoch.Registry.rate+48)*(j+1)+456*j+554+k) := by
  have bound := Nat.mul_le_mul_right k delta
  rw [Nat.succ_mul] at bound
  rw [Nat.add_mul]
  omega


set_option maxRecDepth 6000 in
theorem MarkedEditor.logged_remove (old : MarkedEditor hs j (narrow wide) frame past a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (arg : Argument (narrow wide) p)
    (allowed : CascadePermitted a p big live n) (init : Word) :
    let b := (a.erase p big live).ret
    ∃u price fresh status time,
      Announce.loggedErase.Runs (recordState wide init) (recordState u status) time (wide.size+time) ∧
      MarkedEditor hs j (narrow u) frame fresh b price ∧
      Notice u.heap status (pendingPoints a past) (pendingPoints b fresh) p ∧
      time+cascadeCredit N M n b price fresh≤
        cascadeCredit N M n a fee past+(cascadeBase hs N M j+perPath n)+(inspectTime j+2) := by
  cases old with
  | initial => exact (Finset.notMem_empty _ live).elim
  | active origin warm =>
    obtain ⟨r,call,input,start,result⟩ := origin.inspect_log arg big live
    obtain ⟨y,scan,rfl⟩ := JournalAdapter.InPlace.Expanded.bank_runs wide call
    by_cases seen : Visible a p live
    · by_cases low : Owner.rankZero a p live
      · obtain ⟨_,_,_,go,heap,sep,buf,update,ports,deg⟩ :=
          start.begin_retire p big live input Owner.hidden cleanArm (retire_marked a p big live low) low
        obtain ⟨u,next,tail,d,g,B',w,run,out,apart,done,layer_,ready,paid⟩ :=
          start.cascade_retire limit compareTime p big live warm go heap sep buf update ports deg
        have step := cascadeRemove.bank_runs (fun _ : Fin 1 => .nil) run
        have full := Announce.selecting_runs (cascadeRemove.bank 1) loggedCascade
          (t:=u) (status:=.nil) init scan result (w:=_+1+w) (by
            rw [Announce.selected,ite_eq_left seen,ite_eq_left low,ite_eq_left seen]
            exact step)
        have same := leaf_pending start.history big low
        refine ⟨u,_,_,.nil,_,full,.active done ready,.inr ⟨[],rfl,by simp,?_,?_⟩,?_⟩
        · rw [same,Finset.sdiff_self];rfl
        · simpa using same
        rw [Nat.add_right_comm]
        exact Nat.add_le_add_right
          (removal_price paid le_rfl ((leaf_count big start.history low).trans (Nat.le_succ _))) _
      obtain ⟨u,next,tail,d,g,B',src₀,w,fresh,status,ps,run,out,apart,done,_,ready,
        nd,diff,logs,left,paid⟩ :=
        start.log_visible limit compareTime p big live input warm allowed seen low
      have full := Announce.selecting_runs (cascadeRemove.bank 1) loggedCascade
        (t:=u) (status:=status) init scan result (w:=w) (by
          rw [Announce.selected,ite_eq_left seen,ite_eq_right low,ite_eq_left seen]
          exact run)
      exact ⟨u,_,fresh,status,_,full,.active done ready,.inr ⟨ps,logs,nd,diff,left⟩,by omega⟩
    obtain ⟨r,after,B,go,heap,sep,buf,update,ports,deg⟩ :=
      start.begin_hidden p big live input seen
    obtain ⟨u,next,tail,d,g,B',w,run,out,apart,done,layer_,ready,paid⟩ :=
      start.cascade_retire limit compareTime p big live warm go heap sep buf update ports deg
    have step := cascadeRemove.bank_runs (fun _ : Fin 1 => .scalar 1) run
    have full := Announce.selecting_runs (cascadeRemove.bank 1) loggedCascade
      (t:=u) (status:=.scalar 1) init scan result (w:=_+1+w) (by
        rw [Announce.selected,ite_eq_right seen,ite_eq_right seen]
        exact step)
    have price : Epoch.Registry.rate*(j+1)+62≤Epoch.Registry.rate*(j+1)+8*j+157 := by omega
    refine ⟨u,_,past,.scalar 1,_,full,.active done ready,.inl ⟨rfl,hidden_pending start.history big live⟩,?_⟩
    rw [Nat.add_right_comm]
    exact Nat.add_le_add_right
      (removal_price paid price (outstanding_hidden big start.history p live).le) _

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

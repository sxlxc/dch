module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverPop
import Mathlib.Tactic

/-! Reverse the reclaimed point list for sequential reinsertion. -/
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
variable {u v z : Machine} {status : Point → Status} {w : Word}

open Slot.Primary.Grove.Cleanup (Log)
open Merger.Physical.BridgeCode renaming ops → instructions
variable {xs : List Point} {row : Fin 6 → Word}
set_option maxRecDepth 6000

def reverseLog : Code := .repeatUntil nullTest 0 duplicate

theorem reverse_runs (old : Indexed u h past a fee status n)
    (null : zeroed u) (log_ : Log u.heap (cursor u) ps) (acc : Stack frame h (headWord u) xs) :
    ∃v k,reverseLog.Runs u v (18*ps.length+1) (u.size+ps.length) ∧
      Indexed v k past a fee status n ∧ zeroed v ∧
      Stack frame k (headWord v) (ps.reverse++xs) := by
  induction ps generalizing u h xs with
  | nil =>
    exact ⟨u,h,(Routine.until_done (reg:=0) (body:=duplicate) (atEnd null log_)).mono
      (by simp) (by simp),old,null,by simpa using acc⟩
  | cons p ps ih =>
    obtain ⟨i,r,ptr,hit,x,y,tail⟩ := log_
    obtain ⟨l,free,step⟩ := duplicate_runs (p:=p) ptr hit x y
    let v := pushed u p (r 2) l
    have stay : zeroed v := by simpa [zeroed,v,pushed,Store.put] using null
    have read : cursor v=r 2 := by simp [v,pushed,cursor,Store.put]
    have hd : headWord v=.ptr l := Function.update_self ..
    have next_ : Log v.heap (cursor v) ps := by
      rw [read]
      apply tail.move
      intro j a hj
      exact (Finmap.lookup_insert_of_ne _ (show j≠l from fun eq =>
        free (eq ▸ Finmap.mem_of_lookup_eq_some hj))).trans hj
    obtain ⟨off,ok⟩ := old.push free (pushed_saved u p (r 2) l) rfl
    have now : Stack frame (h.insert l (cell p (headWord u))) (headWord v) (p::xs) := by
      rw [hd];exact .cons p off acc
    obtain ⟨z,k,loop,after,clear,stack⟩ := ih ok stay next_ now
    refine ⟨z,k,(Routine.until_step (more null ptr) step loop).mono ?_ ?_,
      after,clear,?_⟩
    · rw [List.length_cons,Nat.mul_succ];omega
    · have cap := step.output_size
      change v.size≤u.size+1 at cap
      rw [List.length_cons]
      change max (max u.size (u.size+1)) (max v.size (v.size+ps.length))≤_
      omega
    simpa using stack

def initStack : Script total 6 :=
  .seq (assign (.clear (scratch 1))) (assign (.clear (scratch 2)))
def pointToTop : Script total 6 := assign (.copy (scratch 1) (scratch 0))
def snapshot : Code := .seq 0 (initStack.code 0) (.seq 0 reverseLog (pointToTop.code 0))

theorem snapshot_runs (old : Indexed u frame past a fee status n)
    (log_ : Log u.heap (cursor u) ps) :
    ∃v k,snapshot.Runs u v (18*ps.length+8) (u.size+ps.length) ∧
      Indexed v k past a fee status n ∧ zeroed v ∧
      Stack frame k (cursor v) ps.reverse := by
  let v := (u.put (scratch 1) .nil).put (scratch 2) .nil
  have begin_ : initStack.exec u=some v := rfl
  have kept : Safe u v := ((Safe.refl u).put (scratch 1) (by simp [scratch]) .nil).put
    (scratch 2) (by simp [scratch]) .nil
  have empty : headWord v=.nil := by simp [headWord,v,Store.put]
  have eq : cursor v=cursor u := by simp [cursor,v,Store.put]
  obtain ⟨z,k,go,ok,null,stack⟩ := reverse_runs (old.same kept rfl)
    (ps:=ps) (xs:=[]) (frame:=frame) (show zeroed v from Function.update_self ..)
    (by rw [eq];exact log_) (by rw [empty];exact .nil)
  let y := z.put (scratch 0) (headWord z)
  have end_ : pointToTop.exec z=some y := rfl
  have save : Safe z y := (Safe.refl z).put (scratch 0) (by simp [scratch]) _
  have path := Routine.seq_runs 0 (initStack.sound 0 begin_).1
    (Routine.seq_runs 0 go (pointToTop.sound 0 end_).1)
  refine ⟨y,k,path.mono ?_ (max_le (Nat.le_add_right ..) (max_le le_rfl go.output_size)),
    ok.same save rfl,?_,?_⟩
  · have a : initStack.cost=3 := by decide
    have b : pointToTop.cost=1 := by decide
    omega
  · simpa [zeroed,y,Store.put] using null
  rw [show cursor y=headWord z from Function.update_self ..]
  simpa using stack

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

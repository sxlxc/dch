module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverStep
import Mathlib.Tactic

/-! Drain the entire stack with one physical editor shared by every replay step. -/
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

open Slot.Primary.Grove.Cleanup (Log)
open Merger.Physical.BridgeCode renaming ops → instructions
variable {xs : List Point} {row : Fin 6 → Word}
set_option maxRecDepth 6000

set_option maxHeartbeats 900000 in
theorem drain_runs (rates : Clocks) (big : 256≤j)
    (old : Indexed u h past a fee (flags (pendingPoints a past ∪ ps.toFinset) R) n)
    (lim : n+ps.length≤2^(j+1)) (null : zeroed u) (acc : Stack frame h (cursor u) ps)
    (room : Within j (a.data.count+R.card))
    (sub : R⊆pendingPoints a past ∪ ps.toFinset) (unique : ps.Nodup)
    (free : ∀p∈ps,p∉a.data.live ∧ p∉pendingPoints a past) :
    ∃v w,∃b : State hs baseHeap j,∃q future T,
      drain.Runs u v w (u.size+w) ∧ Ready v frame future b q T (n+ps.length) ∧
      b.data.live ∪ T=a.data.live ∪ R ∧ b.data.count+T.card=a.data.count+R.card ∧
      pendingPoints b future=pendingPoints a past ∧
      w+credit rates b q future T≤credit rates a fee past R+(probeTime j+22)*ps.length+1 := by
  induction ps generalizing u h past a fee R n with
  | nil =>
    generalize ptr : cursor u=w' at acc
    cases acc
    simp only [List.toFinset_nil,Finset.union_empty] at old sub
    exact ⟨u,1,a,fee,past,R,
      (Routine.until_done (body:=body) (reg:=0) (atEnd null ptr)).peak_by_time,
      ⟨sub,old⟩,rfl,rfl,rfl,by simp [Nat.add_comm]⟩
  | cons p ps ih =>
    rw [List.toFinset_cons,Finset.union_insert] at old sub
    rw [List.length_cons] at lim
    obtain ⟨fresh,off⟩ := free p (.head _)
    obtain ⟨once,nd⟩ := List.nodup_cons.mp unique
    have single : p∉pendingPoints a past ∪ ps.toFinset := by simp [once,off]
    obtain ⟨go,v,k,w,b,q,future,run,after,zero,tail,live_,total_,kept,eq,paid⟩ :=
      step rates big old (by omega) null acc room fresh off single
    rw [←eq] at after
    have subset : R.erase p⊆pendingPoints b future ∪ ps.toFinset := by
      rw [eq]
      intro x hx
      obtain ⟨diff,mem⟩ := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp (sub mem)).resolve_left diff
    have next_ (x) (hx : x∈ps) : x∉b.data.live ∧ x∉pendingPoints b future := by
      obtain ⟨a₁,a₂⟩ := free x (.tail p hx)
      have diff : x≠p := fun same => once (same ▸ hx)
      rw [eq]
      exact ⟨fun h => a₁ ((Finset.mem_insert.mp (kept h)).resolve_left diff),a₂⟩
    obtain ⟨z,l,d,F,past',T,loop,next,final,cnt,left,cost⟩ :=
      ih after (by omega) zero tail (by rw [total_];exact room) subset nd next_
    rw [List.length_cons,show n+(ps.length+1)=n+1+ps.length by omega]
    refine ⟨z,_,d,F,past',T,(Routine.until_step go run loop).peak_by_time,next,
      final.trans live_,cnt.trans total_,left.trans eq,?_⟩
    rw [Nat.mul_succ];omega

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

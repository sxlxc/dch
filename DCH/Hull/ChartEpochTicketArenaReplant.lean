module

public import DCH.Hull.ChartEpochTicketArenaReserve
import Mathlib.Tactic

/-! Replay the exact point list with the old chart as the external frame and physically release that frame. -/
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
open Slot.Primary.Lift hiding Host logical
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

open LowHistory (Request issued)
open Mixed.Forest.Session (Action updates)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {actions : List Action} {time peak count : ℕ}

namespace Tracked
open ArenaChart
variable {caller : Rows 8} {source dest : Memory8}


namespace Rebuild




def replant : Program := .seq 0 prepare (.seq 0 restore release)
variable {z : Extra}

set_option maxRecDepth 6000 in
theorem replant_runs (hs : Merger.Spec ops rep φ C) (big : 256≤j) (new_ : z 3=.scalar j)
    (old : Listed source caller)
    (streamed : Entries (logical source).heap (first source) ps) (once : ps.Nodup)
    (room : Within j ps.length) :
    ∃t w,∃b : State hs baseHeap j,∃m q future,
      replant.Runs (source.extend z) (t.extend (closed .nil)) w
        (source.size+22*allowance0 hs j+rate measured hs j*ps.length+5) ∧
      Ready t caller future b m q ∅ b.data.count ∧
      b.data.live=ps.toFinset ∧ b.data.count=ps.length ∧ pendingPoints b future=∅ ∧
      reserve t caller future b q ∅ ≤22*allowance0 hs j+rate measured hs j*ps.length+5 ∧
      w+reserve t caller future b q ∅≤
        payment source caller+22*allowance0 hs j+
          rate measured hs j*ps.length+(2*width+27) := by
  have init := startup hs source j
  have empty : (startState hs j).data.live=∅ := rfl
  have count : (startState hs j).data.count=0 := rfl
  obtain ⟨u,k,b,m,q,future,run,active,live_,num,eq,paid⟩ :=
    restore_runs measured big (oldHead source) init (pending_start ..) streamed once
      (by simp [empty]) (by rw [count,zero_add];exact room)
  obtain ⟨t,free,ready,kept⟩ := release_runs old active
  have unit_ : potential measured (cold source j) source.heap
      (original (startState hs j)) (startState hs j) 0 ∅=22*measured.credit (startState hs j) 0 := by
    rw [potential,initial_credit hs big,payment]
    simp [Store.size,cold,zero,Store.put]
  rw [unit_,reserve_eq big] at paid
  have ceiling : measured.credit (startState hs j) 0≤allowance0 hs j+locked hs j := by
    unfold locked;omega
  rw [empty,Finset.union_empty] at live_
  rw [count,zero_add] at num
  have all_ := Routine.seq_runs 0 (prepare_runs source new_) (Routine.seq_runs 0 run free)
  have le : u.size≤source.size+k := run.output_size
  rw [show (cold source j).size=source.size from rfl] at all_
  refine ⟨t,_,b,m,q,future,all_.mono le_rfl (by omega),ready,live_,num,eq,?_⟩
  have hold := kept measured
  rw [reserve_eq big,reserve_eq big] at hold
  constructor <;> omega

end Rebuild

end Tracked
end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

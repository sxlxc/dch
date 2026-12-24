module

public import DCH.Hull.ChartEpochTicketArenaReplant
import Mathlib.Tactic

/-! Rebuild a represented chart at a caller-selected exponent. The physical loop includes revived points, replay, and one complete sweep of all retired rows. -/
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





def program : Program := .seq 0 (Tracked.harvest.bank 4) replant

def buildCost (hs : Merger.Spec ops rep φ C) (j l : ℕ) :=
  22*allowance0 hs j+rate measured hs j*l+5

def cost (hs : Merger.Spec ops rep φ C) (j l n : ℕ) :=
  buildCost hs j l+1384*n+(2*width+329)

/-- Input register three of the extra bank contains the new exponent. The four
extra registers are returned as nil, nil, nil, one. The internal register bank is
then ready for the next operation on exactly the same live set. -/
theorem program_runs {j' : ℕ} {z : Extra} (big : 256≤j') (new_ : z 3=.scalar j')
    (old : Ready source caller past a cap fee R n)
    (room : Within j' (a.data.live ∪ R).card) :
    let l := (a.data.live ∪ R).card
    ∃t w,∃b : State hs baseHeap j',∃m q future,
      program.Runs (source.extend z) (t.extend (closed .nil)) w
        (source.size+4*n+buildCost hs j' l) ∧
      Ready t caller future b m q ∅ l ∧ b.data.live=a.data.live ∪ R ∧ b.data.count=l ∧
      pendingPoints b future=∅ ∧ t.size≤caller.keys.card+buildCost hs j' l ∧
      reserve t caller future b q ∅≤buildCost hs j' l ∧
      w+reserve t caller future b q ∅≤reserve source caller past a fee R+cost hs j' l n := by
  obtain ⟨u,ps,run,listed,streamed,once,all_,paid⟩ := old.harvest
  have len : ps.length=(a.data.live ∪ R).card := by
    rw [←all_,List.toFinset_card_of_nodup once]
  obtain ⟨t,w,b,m,q,future,go,ready,live_,num,clear,light,charge⟩ :=
    replant_runs hs big new_ listed streamed once (len.symm ▸ room)
  rw [all_] at live_
  rw [len] at num light charge go
  rw [num] at ready
  have full := Routine.seq_runs 0 (Tracked.harvest.bank_runs z run) go
  have le := run.output_size
  refine ⟨t,_,b,m,q,future,full.mono le_rfl ?_,ready,live_,num,clear,?_,light,?_⟩
  · unfold buildCost;omega
  · unfold reserve payment at light
    unfold buildCost
    omega
  · have pay : payment source caller≤reserve source caller past a fee R := Nat.le_add_left ..
    unfold cost buildCost
    omega

end Rebuild

end Tracked
end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

module

public import DCH.Hull.ChartEpochTicketReserveSweep
import Mathlib.Tactic

/-! Physically rebuild at a new exponent, including all revived keys and complete retirement of the former chart. -/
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




namespace LocalArena
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
variable {foreign outside : Finset ℕ} {x y : Tracked.Memory8}

variable {caller new_ region : Rows 10} {home dest base₀ : Home}

namespace Replay
set_option maxRecDepth 6000

open Tracked.Rebuild (allowance0)

def renew : Program := .seq 0 (scan.bank 4) (.seq 0 prepare (.seq 0 restore sweep))

def principal (hs : Merger.Spec ops rep φ C) (j l : ℕ) :=
  688*allowance0 hs j+unit hs j*l+5
def totalPrice (hs : Merger.Spec ops rep φ C) (j l budget : ℕ) :=
  principal hs j l+1384*budget+(4*scratchList.length+2*width+331)

variable {budget cr : ℕ} {z : Extra} {j' : ℕ}

theorem renew_runs (big : 256≤j') (power : z 3=.scalar j')
    (ok : Model hs j count budget S cr (localCore home region))
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller)
    (room : Within j' S.card) (fit : S.card≤2^j') :
    ∃t w next credit,
      renew.Runs (home.extend z) (t.extend (closed .nil)) w
        (home.size+4*budget+principal hs j' S.card) ∧
      t.heap=next ∪ caller ∧ next.Disjoint caller ∧
      Model hs j' S.card (2*S.card) S credit (localCore t next) ∧
      credit≤principal hs j' S.card ∧
      w+credit≤cr+totalPrice hs j' S.card budget := by
  obtain ⟨s,xs,read_,old,entries,once,all_,paid⟩ := ok.scan join dis
  have length : xs.length=S.card := by rw [←all_,List.toFinset_card_of_nodup once]
  obtain ⟨r,c,eq,apart,empty,low⟩ := loaded hs s big
  obtain ⟨u,m,k,f,replay,heap,sep,ready,cost⟩ := restore_runs big (oldHead s)
    (cur:=first s) empty eq apart entries once (by simp)
    (by rw [length,zero_add];exact room) (by rw [length,pow_succ];omega)
  rw [all_,Finset.union_empty,length,zero_add,zero_add] at ready
  rw [length] at cost
  obtain ⟨t,next,free,heap',sep',after⟩ := sweep_runs old ready heap sep
  have prep := prepare_runs s power
  have read := scan.bank_runs z read_
  have run := Routine.seq_runs 0 read
    (Routine.seq_runs 0 prep (Routine.seq_runs 0 replay free))
  have end_ : u.size≤s.size+m := replay.output_size
  have seen := read_.output_size
  have size : (cold s j').size=s.size := rfl
  rw [size] at run
  refine ⟨t,_,next,f,run.mono le_rfl ?_,heap',sep',after,?_,?_⟩
  · unfold principal;omega
  · unfold principal;omega
  · unfold totalPrice principal;omega

end Replay

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

module

public import DCH.Hull.ChartEpochTicketReserveCall
import Mathlib.Tactic

/-! Enumerate the full live set and preserve its release spine up to global rebuilding. -/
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

set_option maxRecDepth 6000
open PointerMachine.RecordFields (store)
def harvest : Program := Arena.program ((RecordFields.routine Tracked.readRoster 2).bank 4)

theorem Resident.collect (ok : Resident home caller past a cap fee R n) :
    ∃t xs,harvest.Runs home t (18*(76*n+17)) (home.size+4*n) ∧
      Listed t caller ∧ Entries (core t).heap ((core t).reg (mount 1)) xs ∧
      xs.Nodup ∧ xs.toFinset=a.data.live ∪ R ∧
      18*(76*n+17)+payment t caller≤payment home caller+1384*n+306 := by
  obtain ⟨f,off,ready⟩ := ok.ready.ready
  obtain ⟨v,xs,go,out,once,eq⟩ := Tracked.readRoster_runs ready
  obtain ⟨g,wide⟩ := RecordFields.runs _ (Arena.metadata (logical home).heap) go
  have base : store (Arena.metadata (logical home).heap) (core home)=
      (logical home).base (R:=total) (K:=4) := by
    simp only [core,logical,RecordFields.store,Arena.heap_project]
    rfl
  have run := (RecordFields.routine Tracked.readRoster 2).bank_runs
    ((logical home).extra (R:=total) (K:=4)) wide
  unfold core at base
  rw [base,Store.extend_base,logical_size,logical_size] at run
  obtain ⟨t,path,project,listed⟩ := ok.listed.edit run
  have view : core t=v := by
    rw [core,project]
    simp only [logical,Store.extend,RecordFields.store,Arena.project_heap]
    have ports : (fun i : Fin total => Fin.addCases (motive:=fun _ => Word) v.reg
        ((logical home).extra (R:=total) (K:=4)) (Arena.port i))=v.reg := by
      funext i; simp [Arena.port]
    exact congrArg (fun g => PointerMachine.Store.mk g v.heap) ports
  refine ⟨t,xs,path,listed,by rw [view];exact out,once,eq,?_⟩
  have size := path.output_size
  unfold payment
  omega

variable {budget cr : ℕ}
def scan : Program := .seq 0 ((ClearRegisters.code scratchList).code 0) harvest

theorem Model.scan (ok : Model hs j count budget S cr (localCore home region))
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller) :
    ∃t xs,LocalArena.scan.Runs home t
      (2*scratchList.length+1+18*(76*budget+17)) (home.size+4*budget) ∧
      Listed t caller ∧ Entries (core t).heap ((core t).reg (mount 1)) xs ∧
      xs.Nodup ∧ xs.toFinset=S ∧
      18*(76*budget+17)+payment t caller≤cr+1384*budget+306 := by
  obtain ⟨a,past,cap,fee,R,n,old,rfl,rfl,cnt,m⟩ := ok
  obtain ⟨ready,eq,size⟩ := enter_frame old join dis
  obtain ⟨t,xs,run,after,stream,once,all_,cost⟩ := ready.collect
  have init := ClearRegisters.runs home scratchList 0
  have call := Routine.seq_runs 0 init run
  rw [show (scrub home).size=home.size from rfl] at call
  refine ⟨t,xs,call.mono (by omega) (by omega),after,stream,once,all_,?_⟩
  rw [←eq]
  unfold reserve
  omega

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

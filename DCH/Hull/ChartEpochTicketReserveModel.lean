module

public import DCH.Hull.ChartEpochTicketReserveKernel
import Mathlib.Tactic

/-! Model the owned heap alone. Caller-owned records can vary at each call. -/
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

def Model (hs : Merger.Spec ops rep φ C) (j count budget : ℕ) (B : Finset Point) (cr : ℕ)
    (m : Core) : Prop :=
  ∃a : State hs baseHeap j,∃past cap fee R n,
    Resident (loadCore m) ∅ past a cap fee R n ∧ B=a.data.live ∪ R ∧
    cr=reserve (loadCore m) ∅ past a fee R ∧
    a.data.count+R.card≤count ∧ n+(pendingPoints a past).card≤budget

variable {budget cr : ℕ}

theorem unpack (m : Core) :
    (loadCore m).size=m.size := rfl

theorem Model.first (hs : Merger.Spec ops rep φ C) :
    ∃cr,Model hs 256 0 0 ∅ cr ⟨fun _ => .nil,∅⟩ := by
  let m : Core := ⟨fun _ => .nil,∅⟩
  have cold : ∀i,(loadCore m).reg i=.nil := by
    intro i
    unfold loadCore;rw [cleaned]
    split
    · refine Fin.addCases (m:=9) (n:=regs) (fun j => ?_) (fun j => ?_) i <;>
        simp [m,Store.extend]
    rfl
  refine ⟨_,_,_,_,_,_,_,Resident.boot hs cold,?_,rfl,?_,?_⟩
  · simp [startState];rfl
  · simp [startState];rfl
  simp [pending_start]

theorem enter_frame (old : Resident (loadCore (localCore home region)) ∅ past a cap fee R n)
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller) :
    Resident (scrub home) caller past a cap fee R n ∧
      reserve (scrub home) caller past a fee R=
        reserve (loadCore (localCore home region)) ∅ past a fee R ∧
      home.size=region.keys.card+caller.keys.card :=
  old.attach (load_reg _ _).symm join dis

theorem leave_frame (old : Resident home caller past a cap fee R n)
    (cnt : a.data.count+R.card≤count)
    (lim : n+(pendingPoints a past).card≤budget) :
    ∃region,home.heap=region ∪ caller ∧ region.Disjoint caller ∧
      Model hs j count budget (a.data.live ∪ R) (reserve home caller past a fee R)
        (localCore home region) := by
  obtain ⟨join,dis,post,amt⟩ := old.split
  let m := localHeap home caller
  have same : loadCore (localCore home m.heap)=scrub m := load_full m
  refine ⟨m.heap,join,dis,a,past,cap,fee,R,n,?_,rfl,?_,cnt,lim⟩
  · rw [same];exact post.scrubbed
  rw [same]
  exact amt.symm

theorem Model.unchanged
    (ok : Model hs j count budget S cr (localCore home region))
    (same : scrub dest=scrub home) :
    Model hs j count budget S cr (localCore dest region) := by
  have eq : loadCore (localCore dest region)=loadCore (localCore home region) :=
    congrArg (fun g => PointerMachine.Store.mk g region)
      ((load_reg _ _).trans ((congrArg PointerMachine.Store.reg same).trans (load_reg _ _).symm))
  unfold Model at ok ⊢
  rw [eq]
  exact ok

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

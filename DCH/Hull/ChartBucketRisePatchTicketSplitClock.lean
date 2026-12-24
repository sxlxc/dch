module

public import DCH.Hull.ChartBucketRisePatchTicketSplitBank
import Mathlib.Tactic

/-! Pay for the temporary history term along the actual reported keys. Only the initial flat-directory reserve may be spent, regardless of which endpoint splits. -/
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


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
open Perturb Filter
open Buckets.Seek.Up.Flat.Rise.Adapter.Probe (accepts)
local notation "PP" => Buckets.Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Buckets.Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Buckets.Seek.Up.Flat.Rise.past
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
variable {wide next_ : WideStore 105}

open Buckets.Seek.Up.Flat.Rise.Adapter.Probe (CanInsert CanPass Base)
open Buckets.Seek.Up.Flat.Rise (interim past track values stageOf)
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Fits)
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort (fit_events)
open Buckets.Seek (order)
open Sentinels.Symbolic (Leaf)
open IntervalTree.BTree Maintenance
variable {x : Leaf} {xs ys : List Leaf} {r₀ : Rise.Adapter.Probe.Base}

theorem push_clock (M : ℕ) (large : 256≤r₀.registry.exponent)
    (ready : CanInsert r₀.registry (r₀.atKeys xs) x) :
    ∀ᶠ η in PositiveLimit,∀p : Buckets.Stream.Plan r₀.registry r₀.original η r₀.gone r₀.ticket r₀.reports,
      ProbeClock M r₀.registry (ProbePast p (xs++[x]))+
        reserveSplit M r₀.registry.exponent (r₀.atKeys (xs++[x]))≤
      ProbeClock M r₀.registry (ProbePast p xs)+
        reserveSplit M r₀.registry.exponent (r₀.atKeys xs) := by
  filter_upwards [Rise.projected r₀.registry r₀.original r₀.gone r₀.ticket r₀.reports xs,
    Buckets.Split.projected_events large (r₀.atKeys xs) x] with η world events
  intro p
  obtain ⟨v,_,shadow⟩ := Rise.catalog p large (world p)
  have real_ := events v
  rw [shadow] at real_
  have push : ProbePast p (xs++[x])=x.value r₀.registry.tag η::ProbePast p xs := by
    simp [Rise.past,Rise.values]
  have next : r₀.atKeys (xs++[x])=Buckets.Split.inserted r₀.registry (r₀.atKeys xs) x :=
    Rise.snoc ..
  have paid := event_charge M ready η (RootAddr (stageOf p xs).endpoints.root)
  dsimp only at paid
  rw [real_] at paid
  rw [push,next]
  unfold Rise.clock
  rw [unitsHistory,←Rise.track large p xs,Nat.add_mul]
  omega

theorem packet_clock (M : ℕ) (large : 256≤r₀.registry.exponent)
    (ready : CanPass r₀ xs ys) :
    ∀ᶠ η in PositiveLimit,∀p : Buckets.Stream.Plan r₀.registry r₀.original η r₀.gone r₀.ticket r₀.reports,
      ProbeClock M r₀.registry (ProbePast p (xs++ys))+
        reserveSplit M r₀.registry.exponent (r₀.atKeys (xs++ys))≤
      ProbeClock M r₀.registry (ProbePast p xs)+
        reserveSplit M r₀.registry.exponent (r₀.atKeys xs) := by
  induction ys generalizing xs with
  | nil => simp
  | cons x ys ih =>
    rw [CanPass] at ready
    filter_upwards [push_clock M large ready.1,ih ready.2] with η charge tail
    intro p
    have end_ := (tail p).trans (charge p)
    rw [List.append_assoc,List.singleton_append] at end_
    exact end_

theorem published_clock (M : ℕ) (large : 256≤c.exponent) (ok : accepts c idx ids ticket rs) :
    ∀ᶠ η in PositiveLimit,∀p : Buckets.Stream.Plan c idx η ids ticket rs,
      ProbeClock M c (ProbePast p (Sentinels.Symbolic.endpoints rs))+
        reserveSplit M c.exponent (Buckets.Stream.actual c idx ids ticket rs)≤
      ProbeClock M c p.past+reserveSplit M c.exponent idx := by
  let r₀ : Rise.Adapter.Probe.Base := ⟨c,idx,ids,ticket,rs⟩
  filter_upwards [packet_clock (r₀:=r₀) (xs:=[]) (ys:=Sentinels.Symbolic.endpoints rs) M large ok]
    with η bound
  intro p
  have eq : Shallow (Buckets.Stream.actual c idx ids ticket rs) ↔
      Shallow (r₀.atKeys (Sentinels.Symbolic.endpoints rs)) := by
    unfold Shallow
    rw [Rise.ChildEdit.Ancestor.InPlacePort.actual_root]
    rfl
  unfold reserveSplit
  rw [eq]
  exact bound p

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

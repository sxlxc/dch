module

public import DCH.Hull.ChartBucketRisePatchTicketBegin
public import DCH.Hull.ChartEpochTicketContext
import Mathlib.Tactic

/-! Recover a publication's logical legality at any earlier marker of the same command stream. Only the point map, ticket map, exponent and set of line IDs enter the logical preconditions. -/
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


open Perturb Filter

theorem legal_back {ticket : Point→ℕ}
    (cont : Buckets.Continuation c d q q fb)
    (valid : Buckets.Stream.Legal d idx ids ticket rs) :
    Buckets.Stream.Legal c idx ids ticket rs := by
  have point := cont.point
  have tag := cont.tag
  have exp := cont.exponent
  obtain ⟨reg,extra,pages,page,decoder,names,root,level⟩ := d
  change decoder=c.point at point
  change names=c.tag at tag
  change level=c.exponent at exp
  subst decoder names level
  filter_upwards [valid] with η p
  obtain ⟨z,simple⟩ := p
  let w := z.old.state
  let cur : Buckets.Packet.Catalog c idx η :=
    ⟨⟨w.order,w.shadow,w.decoder,w.tag,w.state,w.point,w.activity,w.sound,w.domain,w.blocks,
      w.parts,w.few,w.ticket,w.published,w.pool,w.scope,w.injective,w.enrolled,w.good,w.rows⟩,
      fun j hj => z.old.registry j ((cont.line j).mpr hj)⟩
  exact ⟨⟨cur,z.frame,z.gone,z.drop,z.published,z.apart,z.blocks,z.parts,z.few,z.ticketed,z.transform,
    z.now,z.ordered,z.labels,z.past,z.track,z.room⟩,simple⟩

theorem Requests.earlier (ok : Requests a d idx cs)
    (cont : Buckets.Continuation c d q q fb) : Requests a c idx cs := by
  induction cs generalizing idx with
  | nil => trivial
  | cons cmd cs ih =>
    rw [Requests] at ok ⊢
    refine ⟨?_,ih ok.2⟩
    cases cmd with
    | publish => exact ⟨legal_back cont ok.1.1,ok.1.2⟩
    | erase => exact ok.1

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

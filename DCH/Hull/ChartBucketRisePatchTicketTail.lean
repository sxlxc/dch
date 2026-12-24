module

public import DCH.Hull.ChartBucketRisePatchTicketStep
import Mathlib.Tactic

/-! Show that all remaining commands and their accounts survive the exact descriptor changes of a transaction. -/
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


open Perturb Filter
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort (Allows)

theorem extra_resume (c : Config) (e : Buckets.Batch.Extras) (q : Rows 6) (fb : FallbackRow) :
    Buckets.Continuation c (atExtra c e) q q fb := by
  have same : SameLines c (atExtra c e) := ⟨rfl,fun _ hi => ⟨hi,rfl⟩⟩
  refine ⟨fun _ _ rd => rd,rfl,rfl,rfl,fun _ => Iff.rfl,fun _ _ => rfl,
    fun _ _ h => same.lines h,fun _ _ _ h => same.reports h,?_⟩
  intro idx ids ticket rs logical
  filter_upwards [logical] with η p
  obtain ⟨z,simple⟩ := p
  let w := z.old.state
  let cur : Buckets.Packet.Catalog (atExtra c e) idx η :=
    ⟨⟨w.order,w.shadow,w.decoder,w.tag,w.state,w.point,w.activity,w.sound,w.domain,w.blocks,
      w.parts,w.few,w.ticket,w.published,w.pool,w.scope,w.injective,w.enrolled,w.good,w.rows⟩,
      z.old.registry⟩
  exact ⟨⟨cur,z.frame,z.gone,z.drop,z.published,z.apart,z.blocks,z.parts,z.few,z.ticketed,z.transform,
    z.now,z.ordered,z.labels,z.past,z.track,z.room⟩,simple⟩

theorem fits_next (cont : Buckets.Continuation c d q q fb) (ok : Accepts c idx rs) :
    Accepts d idx rs := by
  unfold Accepts at *
  split_ifs at * with empty
  · obtain ⟨r,tail,rfl,room⟩ := ok
    have eq : Feed.next d idx r=Feed.next c idx r := (Feed.same_keys cont idx [r]).1
    exact ⟨r,tail,rfl,by rw [eq];exact room.transfer cont⟩
  · exact ok.transfer cont

theorem failures_eq (cont : Buckets.Continuation c d q q fb) (idx : Buckets.Epoch)
    (xs : Buckets.Batch.Edits) :
    Buckets.Batch.failures d idx xs=Buckets.Batch.failures c idx xs := by
  have pt := cont.point
  have tag := cont.tag
  obtain ⟨_,_,_,_,_,_,_,_⟩ := c
  obtain ⟨_,_,_,_,_,_,_,_⟩ := d
  dsimp at pt tag
  subst_vars
  induction xs generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,req⟩ := x
    rw [Buckets.Batch.failures,Buckets.Batch.failures,ih]
    rfl

theorem allowance_eq (cont : Buckets.Continuation c d q q fb) (M : ℕ) (idx : Buckets.Epoch)
    (ids : List ℕ) (ticket : Point→ℕ) (rs : List Sentinels.Symbolic.Report) :
    allowance M d idx ids ticket rs=allowance M c idx ids ticket rs := by
  have same (x : Buckets.Epoch) : Buckets.Stream.schedule d x ticket rs=Buckets.Stream.schedule c x ticket rs := by
    unfold Buckets.Stream.schedule
    have one_ : Buckets.Packet.chunkEdits d x ticket=Buckets.Packet.chunkEdits c x ticket := by
      funext r
      unfold Buckets.Packet.chunkEdits Buckets.Locate.destination Buckets.Locate.location
      rw [cont.tag]
    rw [one_]
  have step : Buckets.Stream.removed d (Buckets.Stream.inserted d idx rs) ids=
      Buckets.Stream.removed c (Buckets.Stream.inserted c idx rs) ids := by
    unfold Buckets.Stream.removed Buckets.Batch.result
    rw [cont.tag,cont.point,(Feed.same_keys cont idx rs).1]
  simp only [allowance,step,cont.exponent,same,failures_eq cont]

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

module

public import DCH.Hull.ChartBucketRisePatchTicketBuffer
import Mathlib.Tactic

/-! A ticket extension retains all old registry lanes. Read their addresses from their unchanged descriptors. -/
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


def KeptLines (c d : Config) :=
  ∀l,c.line l → d.line l ∧
    d.registry.nodes.address (.line l)=c.registry.nodes.address (.line l)

theorem area_grows
    (update : Admission c d f h k)
    (lines : KeptLines c d)
    (before : Registry.Native.At c.registry c.extra h idx.db.links)
    (after_ : Registry.Native.At d.registry d.extra k idx.db.links) :
    c.area f ⊆ d.area f := by
  have prior : ∀r∈c.registry.nodes.live, r∈d.registry.nodes.live ∧
      d.registry.nodes.address r=c.registry.nodes.address r := by
    intro r hr
    cases r with
    | line => exact lines _ hr
    | head => exact ⟨(update.active _).mpr hr,update.head _ hr⟩
  have descriptor (r) (hr : r∈c.registry.nodes.live) : c.registry.nodes.address r∈c.area f :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))
  have lanes (u : Registry.Native.Lane) (i) (hi : i∈c.registry.area u) : i∈d.area f := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨live,eq⟩ := prior r hr
    obtain ⟨_,rd,old⟩ := before.descriptors _ hr
    obtain ⟨_,read,new_⟩ := after_.descriptors _ live
    rw [eq,update.rows _ (descriptor _ hr)] at read
    obtain rfl := Option.some.inj (read.symm.trans rd)
    rw [←Word.ptr.inj ((new_ u).symm.trans (old u))]
    exact Finset.mem_union_right _ (BucketMemory.Native.loc_mem d.registry live (some u))
  intro i hi
  rcases Finset.mem_union.mp hi with page|reg
  · exact Finset.mem_union_left _ (by rw [update.pages];exact page)
  rcases Finset.mem_union.mp reg with desc|link
  · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp desc
    obtain ⟨live,eq⟩ := prior r hr
    rw [←eq]
    exact Finset.mem_union_right _ (BucketMemory.Native.loc_mem d.registry live none)
  rcases Finset.mem_union.mp link with both|x
  · exact (Finset.mem_union.mp both).elim (lanes .actual _) (lanes .canonical _)
  exact lanes .settled _ x

theorem Stored.grow
    (old : Stored a s own rest frame c f A q fb keep)
    (buf : Buffer b a.data.idx cs t k d f A B own q fb more)
    (update : Admission c d f (own ∪ rest) k)
    (lines : KeptLines c d) : c.area f⊆d.area f := by
  have prior := Buckets.LeafPage.lift_archive old.archive (retain own rest)
  exact area_grows (idx:=a.data.idx) update lines prior.index.joint.registry buf.reg.joint.registry

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

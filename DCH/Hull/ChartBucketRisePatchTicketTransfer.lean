module

public import DCH.Hull.ChartBucketRisePatchTicketReindex
public import DCH.Hull.ChartEpochTicketReindex
import Mathlib.Tactic

/-! Transport all editor invariants to the new book and a larger protected endpoint archive. -/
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

open Buckets.Seek.Up (Table Located Entry)
open Buckets.Seek.Up.Flat.Rise.ChildEdit (Reserved Writable)
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Zoning Standing StoredTree zone zoneSet outsideZones)
open Buckets.PairPage (Seat Child)
open NavigationChildren (Cell)

variable {u : Child} {p' : Cell} {y : Entry} {slot_ : ℕ→ℕ} {v : Rows 6}
  {ids_ : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ} {src_ : Rows 6}


theorem retag_keys {F : Rows 6}
    (update : Admission c d f h k)
    (old : Endpoint c f v F idx fb q side)
    (keys : SameKeys c d idx) (more : Preserves q src_) :
    Buckets.Seek.Up.Flat.Catalog d src_ idx fb := by
  have source := Buckets.Seek.Up.Flat.Catalog.mono old.keys_ more
  intro i hi
  have line : c.line i := by
    by_contra miss
    exact hi (Registry.Native.unused_owner (k:=.canonical) old.archive.index.joint.registry miss)
  obtain ⟨l,r,lo,hi,low,high⟩ := (source i hi).keys
  rw [keys.bound] at low high
  rw [←update.line i line] at lo hi
  exact ⟨l,r,lo,hi,⟨low.1,Key.named_valid d.tag _⟩,⟨high.1,Key.named_valid d.tag _⟩⟩

theorem retag_endpoint {F G outer : Rows 6} {keep_ : BlockImage j → Prop}
    (update : Admission c d f h k)
    (old : Endpoint c f v F idx fb q side)
    (keys : SameKeys c d idx)
    (keep : Preserves (mask v F.keys) next)
    (transfer : RetainedRows c d f (mask v F.keys) next)
    (more : Preserves q src_)
    (saved : Preserves src_ (frozen d f next))
    (fresh : ∀i∈src_.keys,i∈(mask v F.keys).keys → i∈q.keys)
    (reg : Registered bank a idx cs ⟨t.extra,k⟩ d f A keep_)
    (cut : A.fallback=some fb)
    (same : ∀i∈d.area f,next.lookup i=k.lookup i)
    (outside : Preserves G outer) (eq : mask outer G.keys=next) :
    Endpoint d f outer G idx fb src_ side := by
  have arc := transfer.archive keys update old.archive reg.forget same cut
  have stable := transfer.stable keys update old.archive.index.routing old.stable
  obtain ⟨p,hp,ptr,row,rd,link⟩ := old.edge
  have read : Preserves src_ next := fun _ _ rd => Buckets.PairPage.mask_keep _ _ _ _ (saved _ _ rd)
  obtain ⟨n,t_,ids_,l,m,edit,assigned⟩ := retag_pages update old keys keep transfer read fresh
  refine ⟨outside,?_,?_,?_,retag_keys update old keys more,?_,?_⟩
  · rw [eq];exact (widen arc).1
  · rw [eq];exact stable
  · rw [eq];exact saved
  · rw [eq,update.root,update.pages]
    exact ⟨p,hp,ptr,row,keep _ _ rd,link⟩
  · rw [eq]
    exact ⟨n,t_,ids_,l,m,edit,assigned⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

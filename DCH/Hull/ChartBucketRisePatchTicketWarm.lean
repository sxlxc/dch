module

public import DCH.Hull.ChartBucketRisePatchTicketExtend
import Mathlib.Tactic

/-! Reopen the live editor after a primary registration. All inputs to the next physical command come from the returned archive, the protected journal and the preserved operands. -/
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


theorem Stored.resume
    (old : Stored a s own rest frame c f A q fb keep)
    (buf : Buffer b a.data.idx cs t k d f A B own q fb more)
    (update : Admission c d f (own ∪ rest) k)
    (lines : KeptLines c d) (keys : SameKeys c d a.data.idx)
    (live : a.data.idx.tree.root≠.empty)
    (post : t.heap=k ∪ frame) (dis : k.Disjoint frame)
    (ptr : t.extra (operand 105 1)=s.extra (operand 105 1))
    (nav : t.extra (operand 105 2)=s.extra (operand 105 2))
    (deg : t.extra (degreeLane 105)=s.extra (degreeLane 105)) :
    ∃tail,k=slice d f k B ∪ tail ∧
      Pending b a.data.idx cs t (slice d f k B) tail frame d f B (sourceRows B own q) fb more := by
  let next := slice d f k B
  have saved : Preserves next k := Buckets.PairPage.mask_keep _ _
  obtain ⟨tail,union,apart⟩ := extract saved
  rw [Finmap.union_comm_of_disjoint apart] at union
  have split : next.Disjoint tail := fun i hi hj => apart i hj hi
  have bound : (next ∪ tail).Disjoint frame := by rw [←union];exact dis
  obtain ⟨free,ext⟩ := (Finmap.disjoint_union_left ..).mp bound
  have all_ := (Finmap.disjoint_union_right ..).mpr ⟨split,free⟩
  have heap : t.heap=next ∪ (tail ∪ frame) := by rw [post,union,Finmap.union_assoc]
  have outside : Preserves (tail ∪ frame) t.heap := by rw [heap];exact Buckets.First.recover all_
  have sub := masked_frame old.heap old.dis
  have eq := masked_frame heap all_
  obtain ⟨read,held⟩ := old.extended buf update lines
  obtain ⟨lift,new_,fresh⟩ := old.enlarged buf
  have old_ := old.endpoint live
  rw [←sub] at read held
  have editor := retag_endpoint update old_ keys read held lift new_ (fun i hi rt => fresh i hi (by rw [sub] at rt;exact rt)) buf.reg buf.cut
    (fun i hi => slice_read i (Finset.mem_union_left _ hi)) outside eq
  rw [←nav] at editor
  have arc := editor.archive
  have stable := editor.stable
  rw [eq] at arc stable
  refine ⟨tail,union,heap,all_,ext,?_,buf.cut,slice_small d f k B,arc,stable,
    fun _ _ rd => Buckets.PairPage.mask_keep _ _ _ _ (new_ _ _ rd),buf.ready,
    ptr.trans (old.serving.root.trans update.root.symm),deg.trans old.degree_,.resume editor⟩
  have reg := buf.registration
  change Registered bank _ _ _ ⟨_,next ∪ tail⟩ _ _ _ (Shared next _ _)
  rw [←union]
  exact reg

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

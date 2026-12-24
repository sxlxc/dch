module

public import DCH.Hull.ChartBucketRisePatchSourcePacket
public import DCH.Hull.ChartEpochTicketCollect
import Mathlib.Tactic

/-! Retain the primary rows and stable line handles while allowing revisions to the owned routing pages. -/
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


def Shared (own q : Rows 6) (keep : BlockImage j → Prop) (x : BlockImage j) :=
  keep x ∧ ∀i∈x.rows,i∈own.keys → i∈q.keys

structure Movement (c d : Config) (f g : Fleet) (h k own next q : Rows 6) : Prop where
  point : d.point=c.point
  tag : d.tag=c.tag
  exponent : d.exponent=c.exponent
  line : ∀j,d.line j ↔ c.line j
  labels : ∀j,c.line j → d.registry.nodes.address (.line j)=c.registry.nodes.address (.line j)
  descriptors : ∀j,c.line j → k.lookup (c.registry.nodes.address (.line j))=h.lookup (c.registry.nodes.address (.line j))
  saved : ∀i∈h.keys,i∉c.area f → (i∈own.keys → i∈q.keys) →
    k.lookup i=h.lookup i ∧ i∉d.area g ∧ (i∈next.keys → i∈q.keys)

theorem Movement.same (post : Movement c d f g h k own next q) : SameLines c d :=
  ⟨post.tag,fun i hi => ⟨(post.line _).mpr hi,post.labels i hi⟩⟩

theorem Movement.cells {book : Rows 6} {D : TicketBook} {owner}
    (post : Movement c d f g h k own next q) (old : Buckets.Lines.Cells c D h book owner)
    (safe : ∀i∈book,k.lookup i=h.lookup i ∧ i∉d.area g) : Buckets.Lines.Cells d D k book owner := by
  refine ⟨?_,?_,?_⟩
  · intro i v rd
    exact (safe _ (Finmap.mem_of_lookup_eq_some rd)).1.trans (old.kept _ _ rd)
  · intro i hi mem
    exact (safe i hi).2 (Finset.mem_union_right _ mem)
  · intro p hp
    obtain ⟨act,⟨v,rd,bk⟩,rev⟩ := old.all_ p hp
    have eq : Buckets.Lines.name d D p=Buckets.Lines.name c D p := post.labels _ act
    refine ⟨(post.line _).mpr act,⟨v,?_,bk⟩,?_⟩
    · rw [eq];exact (post.descriptors _ act).trans rd
    · rw [eq];exact rev

theorem movement {ticket : Point→ℕ}
    (part : h=own ∪ rest) (dis : own.Disjoint rest)
    (before : src.heap=own ∪ frame)
    (read : Preserves q own)
    (after : dst.heap=next ∪ frame)
    (join : k=next ∪ rest) (sep : next.Disjoint rest)
    (done : IP N M c post idx q frame fb ids ticket rs f g e src dst n)
    (keys : next=mask dst.heap frame.keys)
    (live : ∀i,c.line i → c.registry.nodes.address (.line i)∈own.keys) :
    Movement c (atExtra post e) f g h k own next q := by
  have resume := done.resume
  have arc := done.edit.archive
  have saved := done.edit.payload
  rw [←keys] at arc saved
  refine ⟨resume.point,resume.tag,resume.exponent,resume.line,resume.labels,?_,?_⟩
  · intro i hi
    have nw := line_live arc.index ((resume.line i).mpr hi)
    change post.registry.nodes.address (.line i)∈next.keys at nw
    rw [resume.labels _ hi] at nw
    have same := done.descriptors i hi
    rw [before,after,Finmap.lookup_union_left nw,Finmap.lookup_union_left (live _ hi)] at same
    rw [part,join,Finmap.lookup_union_left nw,Finmap.lookup_union_left (live _ hi)]
    exact same
  · intro i hi _ off
    rw [part,Finmap.keys_union] at hi
    rcases Finset.mem_union.mp hi with hit|hit
    · obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (off hit)
      have mem := Buckets.Payload.kept saved (off hit)
      rw [frozen,mask_keys] at mem
      obtain ⟨inside,free⟩ := Finset.mem_sdiff.mp mem
      rw [part,join,Finmap.lookup_union_left hit,Finmap.lookup_union_left inside]
      exact ⟨(Buckets.PairPage.mask_keep _ _ _ _ (saved _ _ rd)).trans (read _ _ rd).symm,free,fun _ => off hit⟩
    · have old : i∉own := fun a => dis _ a hit
      have new_ : i∉next := fun a => sep _ a hit
      rw [part,join,Finmap.lookup_union_right old,Finmap.lookup_union_right new_]
      exact ⟨rfl,fun a => new_ (arc.index.joint.live a),fun a => (new_ a).elim⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

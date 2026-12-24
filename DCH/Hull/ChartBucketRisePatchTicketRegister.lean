module

public import DCH.Hull.ChartBucketRisePatchTicketMove
import Mathlib.Tactic

/-! Re-establish registration, the ticket tree and the protected source after updating a nonempty chart. -/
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


set_option maxRecDepth 4096 in
theorem register
    (prior : Registered bank a idx cs ⟨s.extra,h⟩ c f A (Shared own q keep)) (regs : Preserved s t)
    (post : Movement c d f g h k own next q)
    (cut : A.fallback=some fb)
    (before : h=own ∪ rest) (small : (frozen c f own).keys ⊆ A.rows.keys)
    (after : k=next ∪ rest) (apart : next.Disjoint rest)
    (state : Buckets.At d k g out) :
    Registered bank a out cs ⟨t.extra,k⟩ d g (snapshot d g next fb) (Shared next q keep) := by
  obtain ⟨v,addr,td,dir,table,names,x,w,H,mate,fb_,book,owner,tracked,lay,off,contacts,
    sep,fixed,saved,tail⟩ := prior.queue
  have live (i) (hit : i∈w ∨ i∈book ∨ i∈td.area ∨ i∈v.live) : i∈h.keys := by
    rcases hit with mem|mem|ext
    · exact (off.clean _ (.inl mem)).1
    · exact (off.clean _ (.inr (.inl mem))).1
    · exact tracked.live i ext
  have stable (i) (hit : i∈w ∨ i∈book ∨ i∈td.area ∨ i∈v.live) :
      k.lookup i=h.lookup i ∧ i∉d.area g ∧ (i∈next.keys → i∈q.keys) := by
    apply post.saved _ (live _ hit) (sep _ hit)
    intro mem
    have protected_ := fixed.fixed i (small (by rw [frozen,mask_keys];exact Finset.mem_sdiff.mpr ⟨mem,sep i hit⟩))
    rcases hit with h|h|h|h
    · exact saved.2 i h mem
    · exact (protected_.2.2.2.1 h).elim
    · exact (protected_.2.1 h).elim
    · exact (protected_.2.2.1 h).elim
  have remote : Remote d g w book td v.live := fun i hit => (stable i hit).2.1
  have read (i) (hit : i∈td.area ∨ i∈v.live) : k.lookup i=h.lookup i :=
    (stable i (.inr (.inr hit))).1
  have rank : Preserves w k := fun _ _ rd =>
    (stable _ (.inl (Finmap.mem_of_lookup_eq_some rd))).1.trans (lay.read _ _ rd)
  have cells := post.cells lay.cells (fun i hi =>
    ⟨(stable i (.inr (.inl hi))).1,remote _ (.inr (.inl hi))⟩)
  have primary := kept regs
  have handles := primary.handles h k
  have joint := state.joint
  refine ⟨joint,state.aligned,state.valid,state.distinct,v,addr,td,dir,table,names,x,w,H,mate,fb_,book,owner,
    tracked.survive primary read,⟨?_,post.tag.trans lay.tag,?_,rank,?_,lay.apart,lay.old,cells,
      ⟨joint.registry,joint.closed,?_⟩,⟨post.point.trans lay.names.decode,post.exponent.trans lay.names.level,?_⟩⟩,
    ⟨?_⟩,contacts.transfer (fun i hi => read _ (.inl (Finset.mem_union_left _ hi))),
    remote,harvest fixed cut live sep before small after apart d g,
    ⟨saved.1,fun i hi => (stable _ (.inl hi)).2.2⟩,?_⟩
  · exact lay.layout.retag (fun _ _ => congrFun post.tag _) post.same.old handles.same handles.top handles.bottom
  · rw [handles.number];exact lay.count
  · exact fun i hi hit => remote i (.inl hi) (Finset.mem_union_right _ hit)
  · exact fun i hi => lay.stored.bound i ((post.line i).mp hi)
  · rw [post.tag];exact lay.names.saved
  · intro l hl
    rcases hl with mem|mem|mem
    · exact ⟨Buckets.Lines.included rank mem,(off.clean _ (.inl mem)).2⟩
    · exact ⟨Buckets.Lines.included cells.kept mem,(off.clean _ (.inr (.inl mem))).2⟩
    · exact ⟨BucketMemory.Native.storage_live joint.registry mem,
        fun hit => remote l (.inr (.inr (.inl hit))) (Finset.mem_union_right _ mem),
        fun hit => remote l (.inr (.inr (.inr hit))) (Finset.mem_union_right _ mem)⟩
  · change ReadyQueue _ _ _ (t.extra _) _
    rw [primary.primary];exact tail.retag post.same

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

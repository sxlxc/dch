module

public import DCH.Hull.ChartEpochTicketPublication
import Mathlib.Tactic

/-! A growing publication preserves the full primary bank, the owner table, and the executable remainder of the journal. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

variable {S : Scratch Y} {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

open Buckets
open BucketMemory.Native.Historical (Preserves)
open BucketMemory.Native (storage)
variable {b : Config} {w book : Rows 6} {xs : List ℕ} {A : ArchiveRows}

theorem Registered.publishWith {keep : BlockImage j → Prop} {B : ArchiveRows} {next : IndexState hp}
    (prior : Registered Y a idx cs ⟨s.extra,h⟩ c f A keep) (regs : Y.Kept s t)
    (post : Publication c b f g h k)
    (extend : ∀{w book H mate td xs fb},Protected A h c f w book H mate td xs fb →
      (∀i,i∈w ∨ i∈book ∨ i∈td.area ∨ i∈xs → i∈h.keys) →
      Remote c f w book td xs → Protected B k b g w book H mate td xs fb)
    (joint : Joint b.registry b.extra b.pages b.page b.point k next.db.links g)
    (align : Aligned b.registry b.page g next.db)
    (valid : Valid hp.toVerticalHeap b.point next.db) (distinct : Distinct b.point next.db) :
    Registered Y a next cs ⟨t.extra,k⟩ b g B keep := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,fb,book,owner,tracked,lay,off,contacts,
    sep,fixed,saved,tail⟩ := prior.queue
  have live (i) (hit : i∈w ∨ i∈book ∨ i∈td.area ∨ i∈v.live) : i∈h.keys := by
    rcases hit with mem|mem|ext
    · exact (off.clean _ (.inl mem)).1
    · exact (off.clean _ (.inr (.inl mem))).1
    · exact tracked.live i ext
  have remote : Remote b g w book td v.live := fun i hit => post.remote i (live i hit) (sep i hit)
  have read (i) (hit : i∈td.area ∨ i∈v.live) : k.lookup i=h.lookup i :=
    post.rows _ (tracked.live i hit) (sep i (.inr (.inr hit)))
  have rank : Preserves w k := by
    intro i v rd
    have hi := Finmap.mem_of_lookup_eq_some rd
    exact (post.rows _ (live i (.inl hi)) (sep i (.inl hi))).trans (lay.read _ _ rd)
  have cells := post.cells lay.cells (fun i hi => sep _ (.inr (.inl hi)))
  have kept := regs.handles h k
  refine ⟨joint,align,valid,distinct,v,addr,td,dir,table,ids,x,w,H,mate,fb,book,owner,
    tracked.survive regs read,⟨?_,post.tag.trans lay.tag,?_,rank,?_,lay.apart,lay.old,cells,
      ⟨joint.registry,joint.closed,?_⟩,⟨post.point.trans lay.names.decode,post.exponent.trans lay.names.level,?_⟩⟩,
    ⟨?_⟩,contacts.transfer (fun i hi => read _ (.inl (Finset.mem_union_left _ hi))),
    remote,extend fixed live sep,saved,?_⟩
  · exact lay.layout.retag (fun _ _ => congrFun post.tag _) post.same.old kept.same kept.top kept.bottom
  · rw [kept.number];exact lay.count
  · exact fun i hi hit => remote i (.inl hi) (Finset.mem_union_right _ hit)
  · exact fun i hi => lay.stored.bound i ((post.line i).mp hi)
  · rw [post.tag]
    exact lay.names.saved
  · intro l hl
    rcases hl with mem|mem|mem
    · exact ⟨Lines.included rank mem,(off.clean _ (.inl mem)).2⟩
    · exact ⟨Lines.included cells.kept mem,(off.clean _ (.inr (.inl mem))).2⟩
    · exact ⟨BucketMemory.Native.storage_live joint.registry mem,
        fun hit => remote l (.inr (.inr (.inl hit))) (Finset.mem_union_right _ mem),
        fun hit => remote l (.inr (.inr (.inr hit))) (Finset.mem_union_right _ mem)⟩
  · change ReadyQueue _ _ _ (t.extra _) _
    rw [regs.primary];exact tail.retag post.same

theorem Registered.publish {next : IndexState hp}
    (prior : Registered Y a idx cs ⟨s.extra,h⟩ c f A) (regs : Y.Kept s t)
    (post : Publication c b f g h k)
    (joint : Joint b.registry b.extra b.pages b.page b.point k next.db.links g)
    (align : Aligned b.registry b.page g next.db)
    (valid : Valid hp.toVerticalHeap b.point next.db) (distinct : Distinct b.point next.db) :
    Registered Y a next cs ⟨t.extra,k⟩ b g A :=
  prior.publishWith regs post (fun old _ _ => post.guarded old) joint align valid distinct

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

module

public import DCH.Hull.ChartEpochTicketDecoder
import Mathlib.Tactic

/-! The real trace's published catalog and ticket domain provide a plan for the raw endpoint and line stacks. -/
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

open Maintenance Perturb Filter
variable {η : ℝ}

set_option maxRecDepth 4096 in
theorem construct_simple (old : Registered bank a idx cs ⟨s.extra,h⟩ c f A)
    (entry : PublicationEntry baseHeap.toVerticalHeap c.point c.tag c.exponent idx ids rs η) :
    ∃p : Buckets.Stream.Plan c idx η ids c.tag rs,p.Simple := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,lay,_⟩ := old.queue
  let pool := Finset.range a.book.next
  have live (i) (hi : c.line i) : i∈pool := Finset.mem_range.mpr (lay.stored.bound _ hi)
  let e := entry.order.toOrderEmbedding
  let decode := Sentinels.Symbolic.inversePoint entry.order ∘ c.point
  have decoder : c.point=Relabel.point e ∘ decode :=
    funext fun i => (Sentinels.Symbolic.relabel_inverse entry.order (c.point i)).symm
  have unique : Set.InjOn decode ↑pool := by
    intro i hi k hk eq
    apply decode_injective old hi hk
    rw [←old.naming.2.1,decoder]
    exact congrArg (Relabel.point e) eq
  have scope : entry.shadow.Within pool := by
    intro i u member
    apply live
    by_contra miss
    have absent : idx.db.links.actual.owner i=none :=
      Registry.Native.unused_owner (k:=.actual) old.joint.registry miss
    change (idx.real c.tag η).db.links.actual.owner i=none at absent
    rw [entry.project] at absent
    cases member.symm.trans absent
  have legal := entry.legal
  generalize eq : SecondaryCall.publish ids _=call at legal
  cases legal with
  | erase => contradiction
  | @publish act _ bs after parts more few sound repr _ _ ticket ticket' _ _ frame gone born pub prior now off _ _ =>
    obtain ⟨drop,same⟩ := SecondaryCall.publish.inj eq
    rw [←same] at now
    rw [←drop] at off
    have sub : SubPublished entry.shadow act (c.tag ∘ Relabel.point e)
        (catalogs (catalogsOf bs parts)) := by
      intro i q read
      obtain ⟨r,hr,arc,mem,tag,row⟩ := (pub i q).mp read
      exact ⟨r,prior r hr,arc,mem,tag,row⟩
    let first : Buckets.Packet.Catalog c idx η :=
      ⟨⟨e,entry.shadow,decode,_,entry.project,decoder,act,sound,repr.bounded,bs,parts,few.1,ticket,
        sub,pool,scope,unique,by simp,by simp,by simp⟩,live⟩
    let plan : Buckets.Stream.Plan c idx η ids c.tag rs :=
      ⟨first,frame,gone,drop,pub,off,after,more,few.2,ticket',
      lift (serialError c.tag) η,now,entry.ordered,entry.labels,entry.past,entry.track,entry.room⟩
    have new_ := entry.fresh
    rw [FreshWrites] at new_
    refine ⟨plan,?_,new_.1⟩
    intro i hit written
    obtain ⟨q,mention⟩ := mem_reportHandles.mp hit
    have rd := (pub i q).mpr ((mentions_append ..).mpr (.inl mention))
    apply off i hit
    apply new_.2 i written
    intro absent
    rw [readRecord,absent] at rd
    contradiction

theorem construct_plan (old : Registered bank a idx cs ⟨s.extra,h⟩ c f A)
    (entry : PublicationEntry baseHeap.toVerticalHeap c.point c.tag c.exponent idx ids rs η) :
    Nonempty (Buckets.Stream.Plan c idx η ids c.tag rs) :=
  ⟨(construct_simple old entry).choose⟩

theorem publication_legal (old : Registered bank a idx cs ⟨s.extra,h⟩ c f A)
    (source : ∀ᶠ η in PositiveLimit,Nonempty
      (PublicationEntry baseHeap.toVerticalHeap a.book.decode a.book.tag j idx ids rs η)) :
    Buckets.Stream.Legal c idx ids a.book.tag rs := by
  have names := old.naming
  rw [←names.2.1,←names.1,←names.2.2] at source
  rw [←names.1]
  filter_upwards [source] with η entry
  exact construct_simple old entry.some

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

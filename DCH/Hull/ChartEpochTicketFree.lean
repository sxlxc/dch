module

public import DCH.Hull.ChartEpochTicketRoundtrip
import Mathlib.Tactic

/-! A ticket for a point outside the current primary union has neither an actual nor a canonical owner. This covers reuse of an old ticket as well as its first insertion. -/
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

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Lifted

theorem canonical_scope {U : Type} {E : ℕ→ℕ} {T : Instance U E}
    {H : Type} {price : ℕ→ℕ} {heap : VerticalHeap H price}
    {point tag} (z : Dynamic hs T heap point tag j) (i u : ℕ)
    (held : z.index.db.links.canonical.owner i=some u) :
    i∈z.outer.epoch.lines.image tag := by
  obtain ⟨act,_,pub⟩ := z.staged.valid
  have mention := (pub i (z.index.bounds i,act i)).mp (by simp [readRecord,held])
  obtain ⟨x,mem,same⟩ := frame_member (mem_reportHandles.mpr ⟨_,mention⟩)
  exact Finset.mem_image.mpr ⟨x,frame_covered z.outer ▸ mem,same⟩

theorem owners_free {book : TicketBook} (s : TaggedPhase hs baseHeap.toVerticalHeap book j)
    (p : Point) (fresh : p∉s.live) (named : book.decode (book.tag p)=p) :
    s.idx.db.links.canonical.owner (book.tag p)=none ∧
    s.idx.db.links.actual.owner (book.tag p)=none := by
  obtain ⟨z,ps,sc,cs,tm,prim,frame,tr,_⟩ := s.history
  obtain ⟨η,⟨cmp⟩⟩ := tr.comparison.exists
  let f := pointEquiv cmp.order
  let ticket := book.tag ∘ Relabel.point cmp.order.toOrderEmbedding
  have outside : book.tag p∉cmp.other.outer.epoch.lines.image ticket := by
    rw [cmp.frames.lines]
    intro hit
    obtain ⟨_,mem,eq⟩ := Finset.mem_image.mp hit
    obtain ⟨x,live,rfl⟩ := Finset.mem_image.mp mem
    have id : book.tag x=book.tag p := (congrArg book.tag (f.left_inv x)).symm.trans eq
    have e : x=p := (z.tickets x live).symm.trans ((congrArg book.decode id).trans named)
    rw [frame,e] at live
    exact fresh live
  have canonical : s.idx.db.links.canonical.owner=cmp.other.index.db.links.canonical.owner :=
    congrArg (fun z : Maintenance.Mutable Base => z.db.links.canonical.owner) cmp.project
  have actual : s.idx.db.links.actual.owner=cmp.other.index.db.links.actual.owner :=
    congrArg (fun z : Maintenance.Mutable Base => z.db.links.actual.owner) cmp.project
  rw [canonical,actual]
  constructor
  · by_contra present
    obtain ⟨u,held⟩ := Option.ne_none_iff_exists'.mp present
    exact outside (canonical_scope cmp.other _ u held)
  · by_contra present
    obtain ⟨u,held⟩ := Option.ne_none_iff_exists'.mp present
    exact outside (cmp.other.staged.scope _ u held)

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

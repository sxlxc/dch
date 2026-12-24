module

public import DCH.Hull.ChartEpochTicketMutation
public import DCH.Hull.ChartBucketContinuation
import Mathlib.Tactic

/-! Registration and page growth during publication preserve the primary owner's addresses. -/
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

/-- A publication may add pages and registry nodes. The book of lines
still refers to the same owners, and all rows in the caller's source
footprint remain outside the new resident area. -/
structure Publication (c b : Config) (f g : Fleet) (h k : Rows 6) : Prop where
  point : b.point=c.point
  tag : b.tag=c.tag
  exponent : b.exponent=c.exponent
  line : ∀j,b.line j ↔ c.line j
  labels : ∀j,c.line j → b.registry.nodes.address (.line j)=c.registry.nodes.address (.line j)
  descriptors : ∀j,c.line j → k.lookup (c.registry.nodes.address (.line j))=h.lookup (c.registry.nodes.address (.line j))
  rows : ∀i∈h.keys,i∉c.area f → k.lookup i=h.lookup i
  remote : ∀i∈h.keys,i∉c.area f → i∉b.area g

theorem Publication.same (post : Publication c b f g h k) : SameLines c b :=
  ⟨post.tag,fun i hi => ⟨(post.line _).mpr hi,post.labels i hi⟩⟩

theorem Publication.cells {B : TicketBook} {owner}
    (post : Publication c b f g h k) (old : Lines.Cells c B h book owner)
    (off : ∀i∈book,i∉c.area f) : Lines.Cells b B k book owner := by
  have live (i) (hi : i∈book) := Lines.included old.kept hi
  refine ⟨?_,?_,?_⟩
  · intro i v rd
    have hi := Finmap.mem_of_lookup_eq_some rd
    exact (post.rows i (live i hi) (off i hi)).trans (old.kept _ _ rd)
  · intro i hi mem
    exact post.remote i (live i hi) (off i hi) (Finset.mem_union_right _ mem)
  · intro q hq
    obtain ⟨act,⟨v,rd,bk⟩,rev⟩ := old.all_ q hq
    have eq : Lines.name b B q=Lines.name c B q := post.labels _ act
    refine ⟨(post.line _).mpr act,⟨v,?_,bk⟩,?_⟩
    · rw [eq]
      exact (post.descriptors _ act).trans rd
    · rw [eq];exact rev

theorem Publication.guarded {H mate fb}
    (post : Publication c b f g h k)
    (old : Protected A h c f w book H mate td xs fb) :
    Protected A k b g w book H mate td xs fb := by
  refine ⟨old.cut,?_,?_⟩
  · intro i row rd
    have live := old.read _ _ rd
    exact (post.rows i (Finmap.mem_of_lookup_eq_some live)
      (old.fixed i (Finmap.mem_of_lookup_eq_some rd)).1).trans live
  · intro i hi
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
    exact ⟨post.remote i (Finmap.mem_of_lookup_eq_some (old.read _ _ rd))
      (old.fixed _ hi).1,(old.fixed _ hi).2⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

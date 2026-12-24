module

public import DCH.Hull.ChartLineExtend
import Mathlib.Tactic

/-! A line registration preserves the stored labels and resident regions, including when an old ticket becomes active again. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Lines
open PointerMachine HeapFrame IntervalTree Parametric Incidence
open IntervalTree.Registry.Native (Lane loc moreExtra fresh fresh_free register addKey)
open BucketMemory.Native (storage loc_mem)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {c b : Config} {h k m frame : Rows 6} {i r a : ℕ} {db : Links}
  {p : Point} {v : Record} {s t : Mem} {d : Book}


open Outer.Catalog (TicketBook)
open BucketMemory.Native (Joint Aligned Labels)
open BucketMemory (Valid Distinct)
variable {B : TicketBook} {f : Fleet} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {idx : BucketMemory.State V} {j : ℕ}

variable {before after : Rows 6}

theorem Change.resident (add : Change c b before after db a ((B.intern p).ret.tag p) p)
    (old : Joint c.registry c.extra c.pages c.page c.point h db f)
    (rep : Stored c before db B) (name : c.point=B.decode)
    (installed : Stored b k db (B.intern p).ret)
    (fresh_ : ∃row,k.lookup (b.registry.nodes.address (.line ((B.intern p).ret.tag p)))=some row ∧
      row 4=.scalar p.1 ∧ row 5=.scalar p.2)
    (same : ∀i,i∈c.area f → k.lookup i=h.lookup i)
    (sub : h.keys⊆before.keys) :
    Joint b.registry b.extra b.pages b.page (B.intern p).ret.decode k db f := by
  rw [add.pages.1,add.pages.2]
  have saved (u) (hu : u∈c.registry.nodes.live) :
      k.lookup (c.registry.nodes.address u)=h.lookup (c.registry.nodes.address u) :=
    same _ (Finset.mem_union_right _ (loc_mem _ hu none))
  refine ⟨installed.registry,installed.closed,⟨?_,?_⟩,⟨?_,old.fleet.apart⟩,?_,
    fun u hu => old.allocated u ((add.active u).mp hu)⟩
  · intro u hu
    have hit := (add.active u).mp hu
    rw [add.heads _ hit,saved _ hit]
    exact old.labels.heads u hit
  · intro i hi
    rw [add.live] at hi
    rcases Finset.mem_insert.mp hi with eq|prior
    · cases eq
      rw [((B.intern p).ret.named (B.intern_ok p).2.1).2]
      exact fresh_
    · rw [(add.old _ prior).2,saved _ prior,rep.agree name prior p]
      exact old.labels.points _ prior
  · intro r hr
    exact ResidentFleet.slot_mono (old.fleet.slots _ hr)
      (fun i hi => same i (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r,hr,hi⟩)))
  · apply Finset.disjoint_left.mpr
    intro i hi hit
    exact add.apart _ (sub (old.live (Finset.mem_union_left _ hit)))
      (Finset.disjoint_right.mp old.apart hit) hi

end DCH.Primal.Physical.ChartIndex.Buckets.Lines

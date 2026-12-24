module

public import DCH.Hull.ChartBucketFitPhysical
import Mathlib.Tactic

/-! The same fleet implements the old and new root directories.
The splice changes exactly one published resident and its routing
storage. It leaves all other resident images and incidence rows alone. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)


def Private (c : Config) (m : Fleet) (p : ℕ) (a : Layout) :=
  ∀i∈c.area m,i≠p → i≠a.header → i∉a.mask p

theorem off {i p} (hi : i∈(a.kept p h).keys) : i∉a.mask p := by
  simp only [Layout.kept,externalHeap,NavigationProtectedRefresh.cleared_keys,Finset.mem_sdiff,
    List.mem_toFinset,List.mem_cons,not_or] at hi
  simp only [Layout.mask,List.mem_cons,List.mem_append,not_or]
  tauto

theorem base {p} (image : Contains h a p slot) (head : a.header=slot.header) :
    SecondaryHeader.At h p slot.header slot.image slot.history := by
  rw [←head]
  have ext := NavigationSpliceRepack.lift image (localKept h _)
  have part := ext.base
  obtain ⟨_,rd,_⟩ := part.ports
  obtain ⟨_,hd,_⟩ := part.header
  have same {j} (hj : j∈(Arena.clearedRows h a.ordinary).keys) :
      h.lookup j=(Arena.clearedRows h a.ordinary).lookup j := by
    obtain ⟨row,hit⟩ := Finmap.mem_iff.mp hj
    exact (localKept _ _ _ _ hit).trans hit.symm
  exact NavigationRetirement.base_move part (same (Finmap.mem_of_lookup_eq_some rd))
    (same (Finmap.mem_of_lookup_eq_some hd)) (fun _ h => same (part.state.live h))

variable (made : Built c post epoch fb z a r l u v slot j ord nav side left_ right_ root)
include made

theorem external (safe : Private post b (c.page z.1) a)
    (joint : Joint post.registry post.extra post.pages post.page post.point u.heap db.links b) :
    Private post b (c.page z.1) (updated a r epoch j ord nav) ∧
    ∀i∈post.area b,i≠c.page z.1 → i≠a.header → v.heap.lookup i=u.heap.lookup i := by
  let p := c.page z.1
  have keep (i) (hi : i∈post.area b) (neq : i≠p) (n : i≠a.header) :
      ((updated a r epoch j ord nav).kept p v.heap).lookup i=u.heap.lookup i := by
    obtain ⟨row,hit⟩ := Finmap.mem_iff.mp (joint.live hi)
    have rd := (a.outside p u.heap (safe _ hi neq n)).trans hit
    exact (made.keep _ _ rd).trans hit.symm
  have no : Private post b p (updated a r epoch j ord nav) := by
    intro i hi ne na
    obtain ⟨row,hit⟩ := Finmap.mem_iff.mp (joint.live hi)
    exact off (Finmap.mem_of_lookup_eq_some ((keep _ hi ne na).trans hit))
  exact ⟨no,fun i hi ne na =>
    (Layout.outside _ p v.heap (no _ hi ne na)).symm.trans (keep i hi ne na)⟩

theorem joint_after (safe : Private post b (c.page z.1) a)
    (joint : Joint post.registry post.extra post.pages post.page post.point u.heap db.links b)
    (member : c.page z.1∈post.pages) (at_ : slot=b (c.page z.1)) (head : a.header=slot.header) :
    Joint post.registry post.extra post.pages post.page post.point v.heap db.links b := by
  let p := c.page z.1
  have keep := (external made safe joint).2
  have root_ : (b p).region p⊆ResidentFleet.region post.pages b :=
    fun _ h => Finset.mem_biUnion.mpr ⟨p,member,h⟩
  have separate : p∈ResidentFleet.region post.pages b := root_ (Finset.mem_insert_self ..)
  have header : a.header∈ResidentFleet.region post.pages b := by
    rw [head,at_];exact root_ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have labels (f r) (hr : r∈post.registry.nodes.live) := by
    have mem := BucketMemory.Native.loc_mem post.registry hr f
    have sep := Finset.disjoint_left.mp joint.apart mem
    exact keep _ (Finset.mem_union_right _ mem) (fun eq => sep (eq.symm ▸ separate))
      (fun eq => sep (eq.symm ▸ header))
  refine ⟨joint.registry.mono labels,joint.closed,joint.labels.mono (labels none),
    ⟨?_,joint.fleet.apart⟩,joint.apart,joint.allocated⟩
  intro i hi
  by_cases eq : i=p
  · subst i
    rw [←show slot=b p from at_]
    exact base made.resident head
  · apply ResidentFleet.slot_mono (joint.fleet.slots i hi)
    intro x hx
    have sep := Finset.disjoint_left.mp (joint.fleet.apart i hi _ member eq) hx
    apply keep _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩))
    · exact fun h => sep (h.symm ▸ Finset.mem_insert_self ..)
    · rw [head,at_]
      exact fun h => sep (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

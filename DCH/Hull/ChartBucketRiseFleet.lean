module

public import DCH.Hull.ChartBucketRiseDivide
import Mathlib.Tactic

/-! Verify the old registry and every resident's secondary image on
the heap returned by the split. The sibling is disjoint from the
entire previous fleet, including the left page and its header. -/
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
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}


theorem base_of_resident {image n r d a}
    (res : NavigationRepack.Resident h r d a image n ord nav) :
    SecondaryHeader.At h r a image n := by
  obtain ⟨_,rd,_⟩ := res.base.ports
  obtain ⟨_,hd,_⟩ := res.base.header
  have stay {j} (mem : j∈(Arena.clearedRows h ord).keys) :
      h.lookup j=(Arena.clearedRows h ord).lookup j := by
    obtain ⟨row,hit⟩ := Finmap.mem_iff.mp mem
    exact (localKept _ _ _ _ hit).trans hit.symm
  exact NavigationRetirement.base_move res.base (stay (Finmap.mem_of_lookup_eq_some rd))
    (stay (Finmap.mem_of_lookup_eq_some hd)) (fun _ h => stay (res.base.state.live h))


namespace Divided
variable (made : Divided c post epoch fb x z o a r u v (b (c.page z.1)) A l k' j p d hd ord nav ord' nav')
    (st : Stage c post epoch fb x z o a r u b source q)
include made


theorem keep :
    Preserves (a.kept (c.page z.1) u.heap) (spare v.heap p d hd ord' nav') :=
  fun _ _ rd => spare_kept _ (c.page z.1) a.descriptor a.header ord nav _ _ (made.twins.keep _ _ rd)

theorem full : Preserves (a.kept (c.page z.1) u.heap) v.heap :=
  fun _ _ rd => spare_kept _ p d hd ord' nav' _ _ (made.keep _ _ rd)

theorem page : ∃row rt,v.heap.lookup (c.page z.1)=some row ∧ row 0=.ptr rt := by
  obtain ⟨r,_,_,_,⟨row,rd,ptr⟩,_⟩ := made.twins.lview
  obtain ⟨q,read,rfl⟩ := LeafPage.Numeric.physical rd
  exact ⟨q,r,read,ptr⟩

include st

theorem unchanged (i) (hi : i∈post.area b) (ne : i≠c.page z.1) (other : i≠a.header) :
    v.heap.lookup i=u.heap.lookup i := by
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (st.old.index.joint.live hi)
  exact (made.full _ _ ((a.outside _ _ (st.safe _ hi ne other)).trans rd)).trans rd.symm

theorem outside : post.area b⊆(spare v.heap p d hd ord' nav').keys := by
  intro i hi
  by_cases eq : i=c.page z.1
  · subst i; exact live made.twins.outside _ (by simp)
  by_cases head : i=a.header
  · subst i; exact live made.twins.outside _ (by simp)
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (st.old.index.joint.live hi)
  exact Finmap.mem_of_lookup_eq_some (made.keep _ _ ((a.outside _ _ (st.safe _ hi eq head)).trans rd))

theorem vacant : Enrol.Vacant post b v.heap p hd := by
  have safe := made.outside st
  rw [spare_keys] at safe
  exact ⟨base_of_resident made.split_.right.resident,
    fun mem => (Finset.mem_sdiff.mp (safe mem)).2 (by simp),
    fun mem => (Finset.mem_sdiff.mp (safe mem)).2 (by simp)⟩

theorem public_ : Public post v.heap := by
  have joint := st.old.index.joint
  have atRoot := joint.allocated _ ((st.g.active _).mpr (Or.inr st.active))
  rw [st.g.address _ st.active] at atRoot
  intro i hi
  by_cases eq : i=c.page z.1
  · subst i
    obtain ⟨p,_,rd,ptr⟩ := made.page
    intro row hit t
    obtain rfl := Option.some.inj (hit.symm.trans rd)
    simp [ptr]
  · have mem : i∈(b i).region i := Finset.mem_insert_self ..
    have diff : i≠a.header := by
      rw [st.header]
      exact fun eq' => Finset.disjoint_left.mp (joint.fleet.apart i hi _ atRoot eq) mem
        (eq'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have kept := made.unchanged st i (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,mem⟩)) eq diff
    rw [kept];exact st.pub _ hi

theorem payload : Preserves source (frozen post b v.heap) := by
  intro i row rd
  have mem := Finmap.mem_of_lookup_eq_some (st.catalog _ _ rd)
  have off := Finset.disjoint_left.mp st.old.apart mem
  rw [frozen,PairPage.mask_lookup,ite_eq_right off]
  exact made.full _ _ (st.payload _ _ rd)


theorem joint : Joint post.registry post.extra post.pages post.page post.point v.heap epoch.db.links b := by
  let p := c.page z.1
  have keep := made.unchanged st
  have joint := st.old.index.joint
  have head := st.header
  have member := joint.allocated _ ((st.g.active _).mpr (Or.inr st.active))
  rw [st.g.address _ st.active] at member
  have root_ : (b p).region p⊆ResidentFleet.region post.pages b :=
    fun _ h => Finset.mem_biUnion.mpr ⟨p,member,h⟩
  have separate : p∈ResidentFleet.region post.pages b := root_ (Finset.mem_insert_self ..)
  have header : a.header∈ResidentFleet.region post.pages b := by
    rw [head];exact root_ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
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
    rw [←head]
    exact base_of_resident made.split_.left.resident
  · apply ResidentFleet.slot_mono (joint.fleet.slots i hi)
    intro x hx
    have sep := Finset.disjoint_left.mp (joint.fleet.apart i hi _ member eq) hx
    apply keep _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩))
    · exact fun h => sep (h.symm ▸ Finset.mem_insert_self ..)
    · rw [head]
      exact fun h => sep (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))


end Divided
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

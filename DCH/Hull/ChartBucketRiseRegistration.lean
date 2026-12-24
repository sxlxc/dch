module

public import DCH.Hull.ChartBucketRisePhysical
import Mathlib.Tactic

/-! The sibling registration changes field four on its own page.
Prove both storage certificates, including the left page’s surviving
secondary image, on the heap after registration and root creation. -/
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

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)
include all_


theorem registration :
    let L := first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    Storage dst.heap (c.page z.1) (b (c.page z.1)) L ∧ Storage dst.heap p (Enrol.start hd) R ∧
    marker dst.heap a.descriptor=marker v.heap a.descriptor ∧
    marker dst.heap d=marker v.heap d := by
  let L := first a r epoch j (degree c.exponent) ord nav
  let R := second a r epoch j (degree c.exponent) d hd ord' nav'
  have made := all_.made
  have st := all_.st
  have ln := all_.ln
  have add := ln.add
  obtain ⟨sep,_,_⟩ := parts st made
  obtain ⟨left,right⟩ := contains st made
  have old : Storage v.heap (c.page z.1) (b (c.page z.1)) L :=
    ⟨left,made.split_.leftChildren,made.split_.left.head,st.header⟩
  have apart (i) (hi : i∈L.mask (c.page z.1)) : i≠p :=
    fun eq => sep _ hi (eq.symm ▸ (show p∈R.mask p from List.mem_cons_self))
  have live := st.old.index.joint.allocated _ ((st.g.active _).mpr (Or.inr st.active))
  rw [st.g.address _ st.active] at live
  have lhs : Storage names.first (c.page z.1) (b (c.page z.1)) L := by
    apply old.transport (fun _ hi => add.same _ (old.live _ hi) (apart _ hi)) _ (fun i _ => add.project i)
    intro i hit
    have mem : i∈post.area b := images_inside _ _ (Finset.mem_biUnion.mpr ⟨_,live,hit⟩)
    exact add.same _ (add.before.joint.live mem) (fun eq => add.slot.free (eq ▸ mem))
  have away (i) (hi : i∈cells R.children) :
      i∈v.heap.keys ∧ i∉pages R p := by
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hi
    have exterior := made.exterior _ (List.mem_map_of_mem (List.mem_of_mem_drop hm))
    rw [spare_keys,spare_keys] at exterior
    have hit := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp exterior).1
    exact ⟨hit.1,fun mem => hit.2 (List.mem_toFinset.mpr mem)⟩
  have spine : Spine names.first R.children := by
    refine ⟨made.split_.rightChildren.unique,made.split_.rightChildren.chain.move ?_⟩
    intro e he
    obtain ⟨live,off⟩ := away _ (List.mem_map_of_mem he)
    exact add.same _ live (fun eq => off (by simp [pages,eq]))
  have distinct := made.split_.right.resident.tip.distinct
  obtain ⟨row,read,ptr⟩ := made.split_.right.head
  have same := add.same _ (Finmap.mem_of_lookup_eq_some read) distinct
  have rhs : Storage names.first p (Enrol.start hd) R := by
    obtain ⟨_,rd,step⟩ := add.added
    refine ⟨addresses (enrolled made.split_.right.resident rd step) spine ?_
      (fun _ _ => Finset.notMem_empty _),spine,⟨row,same.trans read,ptr⟩,rfl⟩
    intro i hi
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hi
    rw [spare_keys]
    exact Finset.mem_sdiff.mpr ⟨spine.chain.live mem,
      fun he => (away _ hi).2 (List.mem_toFinset.mp he)⟩
  refine ⟨lhs.save ln.top.save,rhs.save ln.top.save,?_,?_⟩
  · obtain ⟨_,rd,_⟩ := made.split_.left.head
    have same' := add.same _ (Finmap.mem_of_lookup_eq_some rd) (apart _ (by simp [L,Layout.mask,first,updated]))
    simp only [marker,ln.top.save _ _ (same'.trans rd),rd]
  · simp only [marker,ln.top.save _ _ (same.trans read),read]

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

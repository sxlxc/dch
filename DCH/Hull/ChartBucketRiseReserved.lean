module

public import DCH.Hull.ChartBucketRiseRegistration
import Mathlib.Tactic

/-! Separate the ownership lists of both split pages from the new
registry and the caller's frame. Both markers remain outside the
secondary images, even when an old page is split for the first time. -/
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


structure Reserved (c : Config) (m : Fleet) (h : Rows 6) (p : ℕ) (a : Layout) : Prop where
  physical : Storage h p (m p) a
  private_ : Private c m p a
  tip : ∀i,marker h a.descriptor=some (.ptr i) → i∉images c m

variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)
include all_


theorem outside (i) (hi : i∈v.heap.keys) (ne : i≠p) (nh : i≠hd) (old : i∉post.area b) :
    i∉P.area b' := by
  have keep := all_.ln.keep (mask_keep (frozen post b v.heap) {p,hd})
    (by rw [mask_keys];simp) (by rw [mask_keys];simp)
  have mem : i∈(mask (frozen post b v.heap) {p,hd}).keys := by
    rw [mask_keys,frozen,mask_keys]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,old⟩,by simp [ne,nh]⟩
  have later := Payload.kept keep mem
  rw [frozen,mask_keys] at later
  exact (Finset.mem_sdiff.mp later).2

theorem reservation :
    let L := first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    Reserved P b' (mask dst.heap frame.keys) (P.page z.1) L ∧
      Reserved P b' (mask dst.heap frame.keys) (P.page (epoch.tree.fresh+2)) R := by
  let L := first a r epoch j (degree c.exponent) ord nav
  let R := second a r epoch j (degree c.exponent) d hd ord' nav'
  have made := all_.made
  have st := all_.st
  have ln := all_.ln
  obtain ⟨left,right,lmark,rmark⟩ := registration all_
  obtain ⟨lold,rold⟩ := contains st made
  obtain ⟨sep,lkept,rkept⟩ := parts st made
  obtain ⟨lp,rp⟩ := priv st made
  have la := (st.g.active _).mpr (Or.inr st.active)
  have old := ln.old _ la
  have eq := st.g.address _ st.active
  have live := st.old.index.joint.allocated _ la
  rw [eq] at live
  have safe {a' : Layout} {p'}
      (kept : Preserves (a.kept (c.page z.1) u.heap) (a'.kept p' v.heap)) :
      ∀i∈a'.mask p',i∉frame.keys := fun _ hit mem =>
    off (Payload.kept kept (Payload.kept all_.intact.kept mem)) hit
  have ml (i) (hi : marker dst.heap L.descriptor=some (.ptr i)) :
      i∉frame.keys ∧ i∉images P b' := by
    change marker dst.heap a.descriptor=_ at hi
    rw [lmark,made.mark] at hi
    rw [ln.images]
    exact ⟨all_.intact.tip _ hi,st.tip _ hi⟩
  have mr (i) (hi : marker dst.heap R.descriptor=some (.ptr i)) :
      i∉frame.keys ∧ i∉images P b' := by
    change marker dst.heap d=_ at hi
    rw [rmark] at hi
    have away := (made.twins.fresh _ hi).1
    rw [ln.images]
    exact not_or.mp (fun hit => away (all_.inside (Finset.mem_union.mpr hit)))
  have privL : Private P b' (c.page z.1) L := by
    intro i hi ne nh hit
    have mem := real lold made.split_.leftChildren made.split_.left.head i hit
    have sep' := sep _ hit
    exact outside all_ i mem (fun eq => sep' (by simp [eq,Layout.mask]))
      (fun eq => sep' (by simp [eq,Layout.mask,second])) (fun h => lp _ h ne nh hit) hi
  have privR : Private P b' p R := by
    intro i hi ne nh hit
    exact outside all_ i (real rold made.split_.rightChildren made.split_.right.head i hit)
      ne nh (fun h => rp _ h hit) hi
  have restore {a' : Layout} {p'}
      (kept : Preserves (a.kept (c.page z.1) u.heap) (a'.kept p' v.heap))
      (pub : Storage dst.heap p' (b' p') a') (private_ : Private P b' p' a')
      (allocated : p'∈P.pages)
      (tip : ∀i,marker dst.heap a'.descriptor=some (.ptr i) → i∉frame.keys ∧ i∉images P b') :
      Reserved P b' (mask dst.heap frame.keys) p' a' := by
    have clean := safe kept
    refine ⟨pub.restrict clean (fun i hi => all_.area i
      (images_inside _ _ (Finset.mem_biUnion.mpr ⟨_,allocated,hi⟩)))
        (fun i hi => (tip _ hi).1),private_,?_⟩
    intro i hi
    rw [marker,lookup_mask _ (clean _ (by simp [Layout.mask]))] at hi
    exact (tip i hi).2
  constructor
  · have page := (old.2.1.trans eq)
    have slot := old.2.2.1
    rw [page,eq] at slot
    have allocated := ln.detached.joint.allocated _ old.1
    rw [page] at allocated ⊢
    exact restore lkept (slot.symm ▸ left) privL allocated ml
  · have allocated := ln.detached.joint.allocated _ ((ln.active _).mpr (Or.inr (Or.inl rfl)))
    rw [ln.sibling.1] at allocated ⊢
    exact restore rkept (ln.sibling.2.symm ▸ right) privR allocated mr

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

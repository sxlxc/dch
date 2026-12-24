module

public import DCH.Hull.ChartBucketFitBoundary
import Mathlib.Tactic

/-! Recover the local archive and both local routing structures from
the protected ordinary directory and sidecar. No foreign row remains
in any part of the editable representation. -/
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


theorem mask_union (h : Rows F) (A B : Finset ℕ) : mask (mask h A) B=mask h (A∪B) := by
  apply Finmap.ext_lookup
  intro i
  simp only [mask_lookup,Finset.mem_union]
  split_ifs <;> first | rfl | tauto

theorem kept_mask (a : Layout) (j : ℕ) (h : Rows 6) (A : Finset ℕ) :
    a.kept j (mask h A)=masked a j h A := by
  apply Finmap.ext_lookup
  intro i
  simp only [masked,Layout.kept,externalHeap,Arena.clearedRows_lookup,mask,Arena.clearedRows_lookup]
  split_ifs <;> rfl

theorem masked_union (a : Layout) (j : ℕ) (h : Rows 6) (A B : Finset ℕ) :
    masked a j (mask h A) B=masked a j h (A∪B) := by
  unfold masked
  rw [kept_mask,masked,mask_union]

namespace Boundary
variable (p : Boundary c m h epoch fb q z a (.ptr side) A)
include p

theorem resident
    (vis : Shield.Visible (Locate.addr c 0) f fb c.tag h (c.page z.1) (m (c.page z.1)).header
      (store c z) (A∪images c m)) (flags_ : ∀y,f y=a.slot y.1) :
    ∃lo hi,ResidentRoot c m (mask (mask h A) (images c m)) fb z f side lo hi := by
  obtain ⟨r,s,lo,hi,⟨w,hit,ptr⟩,field,raw,nav⟩ := vis
  have edge := p.old.edge
  rw [p.old.header] at edge
  obtain rfl := Up.descriptor field edge
  have member := p.joint.allocated _ p.old.active
  have page : c.page z.1∉images c m := fun mem => (images_off p.joint mem member).1 rfl
  have head : (m (c.page z.1)).header∉images c m := fun mem => (images_off p.joint mem member).2 rfl
  have off := p.private_ (c.page z.1) (by simp [Layout.mask])
  have miss := p.private_ a.header (by simp [Layout.mask])
  rw [p.old.header] at miss
  refine ⟨lo,hi,?_,?_,?_,?_⟩
  · obtain ⟨row,_,rd,_,back⟩ := p.old.page
    obtain rfl := Option.some.inj (hit.symm.trans (LeafPage.data rd))
    rw [lookup_mask _ page,lookup_mask _ off,mask_union,mask_project]
    exact ⟨row,r,rd,ptr,back,raw⟩
  · rw [mask_union,mask_project];exact nav
  · obtain ⟨row,rd,link⟩ := edge
    rw [mask_project,mask_project]
    exact ⟨row,by rw [lookup_mask _ head,lookup_mask _ miss,rd],link⟩
  · intro e he
    obtain ⟨_,_,y,rfl,seat,_⟩ := aligned p.align he
    rw [flags_]
    exact ⟨y,rfl,seat.mono (smaller _ _ _ _)⟩

theorem ready (rootData : ResidentRoot c m (mask (mask h A) (images c m)) fb z f side left_ right_)
    (ext_ : epoch.tree.extents z.1=Sentinels.Symbolic.self 1 z) :
    Ready c m (mask h A) epoch fb q z a (.ptr side) := by
  have pub : Public c (mask h A) := fun i hi v rd => p.old.pub _ hi _ (mask_keep _ _ _ _ rd)
  have prior : Preserves (masked a (c.page z.1) (mask h A) (images c m)) h :=
    fun _ _ rd => mask_keep _ _ _ _ (mask_keep _ _ _ _ (smaller _ _ _ _ _ _ rd))
  obtain ⟨archive,stable⟩ := rebuild p.old.archive p.old.active rootData p.joint pub
    p.term prior (smaller _ _ _ _) (p.old.keys_.mono p.payload)
  have eq : reopen c z.1=c := by unfold reopen;rw [←p.old.ptr]
  have tree : stamped epoch z=epoch := by
    unfold stamped
    rw [←p.old.root_,←ext_,Function.update_eq_self]
  rw [eq,tree] at archive stable
  refine ⟨p.old.root_,p.old.ptr,archive,stable,?_,pub,p.table,p.contents,p.old.header,p.old.safe,
    p.term,p.align,?_,p.old.keys_,p.payload⟩
  · obtain ⟨v,rd,ptr⟩ := p.old.edge
    rw [mask_project]
    exact ⟨v,(lookup_mask _ (p.private_ a.header (by simp [Layout.mask]))).trans rd,ptr⟩
  · intro i hit
    rw [Shield.marker,p.descriptor] at hit
    exact p.old.tip i hit

end Boundary

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

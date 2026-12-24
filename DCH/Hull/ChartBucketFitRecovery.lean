module

public import DCH.Hull.ChartBucketFitProtected
import Mathlib.Tactic

/-! After a protected splice the caller frame survives unchanged.
The new directory works with or without the caller rows and all
space charged for those rows can be returned to the caller. -/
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


theorem less_visible {α} {child slot : α→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store α}
    {B : Finset ℕ} {tag : Point→ℕ}
    (vis : Shield.Visible child slot fb tag h i j st (A∪B)) : Shield.Visible child slot fb tag h i j st B := by
  have keep := NavigationSpliceRepack.projected (mask_subset (A:=B) (B:=A∪B) Finset.subset_union_right h)
  rw [mask_project,mask_project] at keep
  obtain ⟨root,side,lo,hi,ptr,link,raw,nav⟩ := vis
  exact ⟨root,side,lo,hi,ptr,link,raw.mono keep,nav.mono keep⟩

theorem prepared_framed (st : Stage c post epoch fb x z o a r u b source q)
    (guarded : Protected c post epoch fb x z o a r u b frame.keys)
    (free : Intact c z a u.heap q source frame)
    (made : Built c post epoch fb z a r l u v (b (c.page z.1)) j ord nav side left_ right_ root)
    (arity_ : l.arity=z.2.arity+1)
    (shape : namedSide c l=(Sentinels.Symbolic.RecordKeys.Store.pack (lo c epoch x z o)
      (entries c epoch x z o) (z.2.arity+1)).ret)
    (vis : Shield.Visible (Locate.addr post 0) (flags a r epoch) fb post.tag v.heap (c.page z.1) a.header
      (namedSide c l) (frame.keys∪images post b))
    (marker : Shield.marker v.heap a.descriptor=Shield.marker u.heap a.descriptor) :
    let target := stamped (terminal epoch x) (z.1,l)
    let descriptor := updated a r epoch j ord nav
    Preserves frame v.heap ∧
    Ready (reopen post z.1) b (mask v.heap frame.keys) target fb source (z.1,l) descriptor (.ptr side) := by
  let next := updated a r epoch j ord nav
  have page := st.g.address _ st.active
  have full := prepared_after st made arity_ shape (less_visible vis) marker
  have readable : Preserves frame (next.kept (c.page z.1) v.heap) :=
    fun _ _ rd => made.keep _ _ (free.kept _ _ rd)
  have keep : Preserves (masked a (c.page z.1) u.heap (frame.keys∪images post b))
      (masked next (c.page z.1) v.heap (frame.keys∪images post b)) :=
    NavigationSpliceRepack.hide made.keep (frame.keys∪images post b).toList
  obtain ⟨rows,_⟩ := guarded.ready j
  rw [←packed st.g.tag shape st.prep.length] at rows
  have edge : Boundary (reopen post z.1) b v.heap (stamped (terminal epoch x) (z.1,l)) fb source
      (z.1,l) next (.ptr side) frame.keys := by
    refine ⟨full,?_,?_,free.free,?_,?_,?_⟩
    · intro i hi hit
      exact Finset.disjoint_left.mp st.old.apart (Payload.kept free.archive hit) hi
    · change ∀i∈next.mask (post.page z.1),i∉frame.keys
      rw [page]
      exact fun i hi hit => off (Payload.kept readable hit) hi
    · intro i h
      exact free.tip i (marker.symm.trans h)
    · apply coverage_reopen (c:=post) (z:=(z.1,l)) (epoch:=terminal epoch x)
      change Coverage post (masked next (post.page z.1) (mask v.heap frame.keys) (images post b))
        (terminal epoch x) fb z.1
      rw [page,masked_union]
      exact guarded.term.mono keep
    · apply Aligned.remap (c:=post) (z:=(z.1,l))
      change Aligned post (masked next (post.page z.1) (mask v.heap frame.keys) (images post b)) fb (z.1,l) next
      rw [page,masked_union]
      exact move rows keep
  have view : Shield.Visible (Locate.addr (reopen post z.1) 0) (flags a r epoch) fb post.tag v.heap
      (post.page z.1) (b (post.page z.1)).header (store post (z.1,l)) (frame.keys∪images post b) := by
    have same : store post (z.1,l)=namedSide c l := by
      change namedSide post l=_
      simp only [namedSide,st.g.tag]
    rw [page,←st.header,same];exact vis
  obtain ⟨lo,hi,data⟩ := edge.resident view
    (fun y => by simp [flags,slots,next,updated,Function.update_apply])
  exact ⟨fun _ _ rd => next.subset _ _ _ _ (readable _ _ rd),edge.ready data (Function.update_self ..)⟩


end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

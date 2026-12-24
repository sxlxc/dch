module

public import DCH.Hull.ChartBucketFitStage
import Mathlib.Tactic

/-! Both routing structures and their terminal metadata are available
independently of the chart cells. The masked and full views agree on
the resident's actual pointers, including the published sidecar. -/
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
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}


theorem Aligned.remap (row : Aligned c h fb z a) : Aligned (reopen c z.1) h fb z a := by
  have each {p e} (rel : Located c h fb a.slot p e) :
      Located (reopen c z.1) h fb a.slot p e := by
    obtain ⟨y,rfl,seat,ptr⟩ := rel
    exact ⟨y,rfl,⟨seat.live,seat.page,seat.use⟩,ptr⟩
  exact List.Forall₂.imp (fun _ _ r => each r) row

theorem smaller (a : Layout) (p : ℕ) (h : Rows 6) (A : Finset ℕ) :
    Preserves (masked a p h A) (mask h A) :=
  NavigationSpliceRepack.hide (a.subset p h) A.toList

theorem visible_route (data : ResidentRoot c m h fb z f side left_ right_)
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m)
    (member : c.page z.1∈c.pages)
    (vis : Shield.Visible (Locate.addr c 0) f fb c.tag h (c.page z.1) (m (c.page z.1)).header
      (store c z) (images c m))
    (align : Aligned c (masked a (c.page z.1) h (images c m)) fb z a)
    (flags_ : ∀y,f y=a.slot y.1) :
    ∃lo hi,ResidentRoot c m (mask h (images c m)) fb z f side lo hi := by
  obtain ⟨r,s,lo,hi,⟨w,hit,ptr⟩,field,raw,nav⟩ := vis
  obtain rfl := descriptor field data.base
  have page : c.page z.1∉images c m := fun mem => (images_off joint mem member).1 rfl
  have head : (m (c.page z.1)).header∉images c m := fun mem => (images_off joint mem member).2 rfl
  refine ⟨lo,hi,?_,?_,?_,?_⟩
  · obtain ⟨row,_,rd,_,back,_⟩ := data.link
    obtain rfl := Option.some.inj (hit.symm.trans (LeafPage.data rd))
    rw [PairPage.mask_lookup,ite_eq_right page,mask_project]
    exact ⟨row,r,rd,ptr,back,raw⟩
  · rw [mask_project];exact nav
  · obtain ⟨row,rd,edge⟩ := data.base
    rw [mask_project]
    exact ⟨row,by rw [PairPage.mask_lookup,ite_eq_right head,rd],edge⟩
  · intro e he
    obtain ⟨_,_,y,rfl,seat,_⟩ := aligned align he
    rw [flags_]
    exact ⟨y,rfl,seat.mono (smaller _ _ _ _)⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

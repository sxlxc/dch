module

public import DCH.Hull.ChartBucketFitFirstLeaves
public import DCH.Hull.ChartBucketFitInitial
import Mathlib.Tactic

/-! Restrict the initialized two-child layout to its own records.
The old archive and the new root each protect different addresses.
The two local leaves supply all key bounds. -/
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

namespace Shield
variable {xx yy : Child} {lo_ hi_ p r_ d_ h_ : ℕ} {g : Rows 6} {book : Enrol.Book} {row : Fin 6→Word}


theorem local_entry (left : Seat c (mask h A) fb xx lo_)
    (ptr : Held (Arena.project h) (c.page xx.1) 3 (.ptr j)) :
    Held (Arena.project (mask h A)) (c.page xx.1) 3 (.ptr j) := by
  obtain ⟨r,rd,_,_⟩ := left.page
  obtain ⟨v,read,eq⟩ := ptr
  obtain rfl := Option.some.inj (read.symm.trans (LeafPage.data (mask_keep _ _ _ _ rd)))
  exact ⟨_,LeafPage.data rd,eq⟩

theorem local_pair (made : Initial c fb xx yy lo_ hi_ h g r_ d_ h_ cs ord nav)
    (add : Enrol.Added c p r_ g k db book row)
    (left : Seat c (mask h A) fb xx lo_) (right : Seat c (mask h A) fb yy hi_)
    (unused : ¬c.active p) (ne : xx.1≠yy.1) :
    let post := Enrol.expand c book p r_ (.ptr r_)
    let z := layout xx lo_ hi_ d_ h_ ord nav cs
    Aligned post (z.kept r_ (mask k A)) fb (Sentinels.Symbolic.pair p xx yy) z := by
  let post := Enrol.expand c book p r_ (.ptr r_)
  let a := layout xx lo_ hi_ d_ h_ ord nav cs
  have kept : Preserves (mask h A) (a.kept r_ (mask k A)) := by
    rw [kept_mask]
    exact NavigationSpliceRepack.hide (available made add) A.toList
  obtain ⟨u,v,shape,lp,tp⟩ := made.order
  obtain ⟨first,ptr1⟩ := child add unused kept left (local_entry left lp)
  obtain ⟨last,ptr2⟩ := child add unused kept right (local_entry right tp)
  have one : Located post (a.kept r_ (mask k A)) fb a.slot u (PairPage.item post xx) :=
    ⟨xx,rfl,by simpa [a,layout] using first,ptr1⟩
  have two : Located post (a.kept r_ (mask k A)) fb a.slot v (PairPage.item post yy) :=
    ⟨yy,rfl,by simpa [a,layout,ne.symm] using last,ptr2⟩
  change List.Forall₂ (Located post (a.kept r_ (mask k A)) fb a.slot) a.children
    [PairPage.item post xx,PairPage.item post yy]
  rw [show a.children=[u,v] from shape]
  exact .cons one (.cons two .nil)

theorem local_term (made : Initial c fb xx yy lo_ hi_ h g r_ d_ h_ cs ord nav)
    (add : Enrol.Added c p r_ g k db book row)
    (unused : ¬c.active p) (term : Coverage c (mask h A) epoch fb p)
    (tree : Sentinels.Symbolic.State) (same : ∀i,c.active i → tree.extents i=epoch.tree.extents i) :
    Coverage (Enrol.expand c book p r_ (.ptr r_)) ((layout xx lo_ hi_ d_ h_ ord nav cs).kept r_ (mask k A))
      {epoch with tree:=tree} fb p := by
  let post := Enrol.expand c book p r_ (.ptr r_)
  have growth : Growth c post p := by
    refine ⟨unused,add.head_iff,rfl,?_,fun _ hi => add.old _ hi⟩
    exact fun i hi => Function.update_of_ne (fun (eq : i=p) => unused (eq ▸ hi)) ..
  rw [kept_mask]
  intro i hi ne
  have old := ((add.head_iff _).mp hi).resolve_left ne
  obtain ⟨y,n,rfl,seat,eq⟩ := term i old ne
  exact ⟨_,n,rfl,growth.seat seat (NavigationSpliceRepack.hide (available made add) A.toList),
    (same _ old).trans eq⟩

theorem initial_boundary (old : Archive c h m epoch q fb)
    (made : Initial c fb xx yy lo_ hi_ h g r_ d_ h_ cs ord nav)
    (add : Enrol.Added c p r_ g k epoch.db book row)
    (left : Seat c (mask h A) fb xx lo_) (right : Seat c (mask h A) fb yy hi_)
    (unused : ¬c.active p) (ne : xx.1≠yy.1) (term : Coverage c (mask h A) epoch fb p)
    (tree : Sentinels.Symbolic.State) (same : ∀i,c.active i → tree.extents i=epoch.tree.extents i)
    (live : A⊆q.keys) (clear : ∀i∈source.keys,i∉A) (tip : ∀i,marker g d_=some (.ptr i) → i∉A)
    (none_ : images (Enrol.expand c book p r_ (.ptr r_)) (Enrol.extend m r_ h_)=∅)
    (full : Ready (Enrol.expand c book p r_ (.ptr r_)) (Enrol.extend m r_ h_) k {epoch with tree:=tree}
      fb source (Sentinels.Symbolic.pair p xx yy) (layout xx lo_ hi_ d_ h_ ord nav cs) (.ptr side)) :
    Boundary (Enrol.expand c book p r_ (.ptr r_)) (Enrol.extend m r_ h_) k {epoch with tree:=tree}
      fb source (Sentinels.Symbolic.pair p xx yy) (layout xx lo_ hi_ d_ h_ ord nav cs) (.ptr side) A := by
  let post := Enrol.expand c book p r_ (.ptr r_)
  have ptr : post.page (Sentinels.Symbolic.pair p xx yy).1=r_ := Function.update_self ..
  have offR : r_∉q.keys := fun hit => (made.apart _ (Payload.kept old.reads hit)).2.2.2.1 rfl
  have offA : h_∉q.keys := fun hit => (made.apart _ (Payload.kept old.reads hit)).2.2.2.2.2 rfl
  have frozen_ := PairPage.kept (LeafPage.lift_archive old made.keep) add (made.vacant old.index) offR offA
  refine ⟨full,?_,?_,clear,?_,?_,?_⟩
  · intro i hi mem
    have seen := Payload.kept frozen_ (live mem)
    rw [mask_keys] at seen
    exact (Finset.mem_sdiff.mp seen).2 hi
  · rw [ptr]
    exact fun i hi mem => off (Payload.kept (available made add) (Payload.kept old.reads (live mem))) hi
  · intro i hit
    obtain ⟨row,rd,_⟩ := made.created.head
    have same_ := add.same _ (Finmap.mem_of_lookup_eq_some rd) made.created.resident.tip.distinct
    apply tip i
    change marker k d_=some (.ptr i) at hit
    rwa [marker,same_] at hit
  · rw [ptr,none_,masked,mask_empty]
    exact local_term made add unused term tree same
  · rw [ptr,none_,masked,mask_empty]
    exact local_pair made add left right unused ne

end Shield

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

module

public import DCH.Hull.ChartBucketFitExecute
public import DCH.Hull.ChartBucketSeekCreate
import Mathlib.Tactic

/-! The newly allocated two-leaf directory is suitable for the next
arbitrary endpoint. The input payload survives registration outside
the parent's writable spine and both routing arenas. -/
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
open Merger.Physical.BridgeCode (Script Atom ops)
variable {N M : ℕ}


open PairPage (RootData)
variable {xx yy : Child} {lo_ hi_ p r_ d_ h_ : ℕ} {g : Rows 6} {book : Enrol.Book} {row : Fin 6→Word}

theorem first_private (old : Archive c h m epoch q fb)
    (made : Initial c fb xx yy lo_ hi_ h g r_ d_ h_ cs ord nav)
    (add : Enrol.Added c p r_ g k db book row) :
    Private (Enrol.expand c book p r_ (.ptr r_)) (Enrol.extend m r_ h_) r_ (layout xx lo_ hi_ d_ h_ ord nav cs) := by
  let a := layout xx lo_ hi_ d_ h_ ord nav cs
  have res : Contains g a r_ (Enrol.start h_) := by
    apply NavigationSpliceRepack.restrict made.created.resident cs made.spine.chain
    intro j mem
    obtain ⟨ordinary,history,site,desc,header⟩ := made.external j mem
    exact ⟨site,desc,header,ordinary,history,by simp⟩
  have live := real res made.spine made.created.head
  intro i hi ne nh hit
  refine add.free (made.vacant old.index) _ (live _ hit) ne nh ?_ hi
  intro inside
  obtain ⟨cell,ordinary,history,site,desc,header⟩ := made.apart _ (old.index.joint.live inside)
  simp [Layout.mask,layout,cell,ordinary,history,site,desc,header] at hit

theorem first_term (made : Initial c fb xx yy lo_ hi_ h g r_ d_ h_ cs ord nav)
    (add : Enrol.Added c p r_ g k db book row)
    (unused : ¬c.active p) (term : Coverage c h epoch fb p)
    (tree : Sentinels.Symbolic.State) (same : ∀i,c.active i → tree.extents i=epoch.tree.extents i) :
    Coverage (Enrol.expand c book p r_ (.ptr r_)) ((layout xx lo_ hi_ d_ h_ ord nav cs).kept r_ k)
      {epoch with tree:=tree} fb p := by
  let post := Enrol.expand c book p r_ (.ptr r_)
  have growth : Growth c post p := by
    refine ⟨unused,add.head_iff,rfl,?_,fun _ hi => add.old _ hi⟩
    exact fun i hi => Function.update_of_ne (fun (eq : i=p) => unused (eq ▸ hi)) ..
  intro i hi ne
  have old := ((add.head_iff _).mp hi).resolve_left ne
  obtain ⟨y,n,rfl,seat,eq⟩ := term i old ne
  exact ⟨_,n,rfl,growth.seat seat (available made add),(same _ old).trans eq⟩

theorem first_ready (old : Archive c h m epoch q fb)
    (made : Initial c fb xx yy lo_ hi_ h g r_ d_ h_ cs ord nav)
    (add : Enrol.Added c p r_ g k epoch.db book row) (rd : g.lookup r_=some row)
    (left : Seat c h fb xx lo_) (right : Seat c h fb yy hi_) (ne : xx.1≠yy.1)
    (unused : ¬c.active p) (term : Coverage c h epoch fb p)
    (tree : Sentinels.Symbolic.State) (shape : tree.root=.live 1 (Sentinels.Symbolic.pair p xx yy))
    (head : tree.extents p=Sentinels.Symbolic.self 1 (Sentinels.Symbolic.pair p xx yy))
    (same : ∀i,c.active i → tree.extents i=epoch.tree.extents i)
    (keys_ : Catalog c source epoch fb) (saved : Preserves source q)
    (blank : Bare (Enrol.expand c book p r_ (.ptr r_)) k (Enrol.extend m r_ h_))
    (data : RootData (Enrol.expand c book p r_ (.ptr r_)) (Enrol.extend m r_ h_) k fb xx yy lo_ hi_ p side left_ right_) :
    let post := Enrol.expand c book p r_ (.ptr r_)
    let fleet := Enrol.extend m r_ h_
    Ready post fleet k {epoch with tree:=tree} fb source (Sentinels.Symbolic.pair p xx yy)
      (layout xx lo_ hi_ d_ h_ ord nav cs) (.ptr side) ∧ Continuation c post source source fb := by
  let post := Enrol.expand c book p r_ (.ptr r_)
  let fleet := Enrol.extend m r_ h_
  have slot := made.vacant old.index
  have prior := LeafPage.lift_archive old made.keep
  have lx : xx.1≠p := fun eq => unused (eq ▸ left.live)
  have ly : yy.1≠p := fun eq => unused (eq ▸ right.live)
  have lp := (left.mono made.keep).added add rd lx (slot.fresh prior.index _ left.live) (.ptr r_)
  have rp := (right.mono made.keep).added add rd ly (slot.fresh prior.index _ right.live) (.ptr r_)
  have off : r_∉q.keys := fun hit => (made.apart _ (Payload.kept old.reads hit)).2.2.2.1 rfl
  have free : h_∉q.keys := fun hit => (made.apart _ (Payload.kept old.reads hit)).2.2.2.2.2 rfl
  obtain ⟨after_,stable⟩ := RootData.archive prior add slot rd unused off free tree shape head same
    lp rp ne blank data
  have address : post.page p=r_ := Function.update_self ..
  have hdr : fleet (post.page p)=Enrol.start h_ := by rw [address];exact Function.update_self ..
  have payload := PairPage.kept prior add slot off free
  obtain ⟨tab,_⟩ := initialized made add rd left right unused ne
    (show Preserves source h from fun _ _ row => old.reads _ _ (saved _ _ row))
  have none_ : images post fleet=∅ := no_images blank
  refine ⟨⟨shape,congrArg Word.ptr address.symm,after_,stable,?_,fun j hj => (blank _ hj).2,
    tab,?_,?_,?_,?_,?_,?_,?_,
    (fun _ _ row => payload _ _ (saved _ _ row))⟩,add.continuation _ (fun _ _ rd => rd)⟩
  · have edge : Held (Arena.project k) (fleet (post.page p)).header 3 (.ptr side) := data.base
    rw [hdr] at edge;exact edge
  · change Contains k _ (post.page p) (fleet (post.page p))
    rw [hdr,address];exact (connected made add rd).1
  · change h_=(fleet (post.page p)).header
    rw [hdr];rfl
  · change Private post fleet (post.page p) _
    rw [address];exact first_private old made add
  · unfold masked
    rw [none_,mask_empty]
    change Coverage post ((layout xx lo_ hi_ d_ h_ ord nav cs).kept (post.page p) k) _ fb p
    rw [address];exact first_term made add unused term tree same
  · unfold masked
    rw [none_,mask_empty]
    exact tab.alignment
  · intro i _;rw [none_];exact Finset.notMem_empty _
  · intro i hi
    obtain ⟨l,r,low,high,lk,rk⟩ := (keys_ i hi).keys
    refine ⟨l,r,?_,?_,lk,rk⟩
    · simpa [Enrol.expand,Registry.Native.moreExtra] using low
    · simpa [Enrol.expand,Registry.Native.moreExtra] using high

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

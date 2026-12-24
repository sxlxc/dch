module

public import DCH.Hull.ChartBucketFitTable
import Mathlib.Tactic

/-! A root refresh changes the logical extent at the root only. The
other extents can be recovered from the actual leaf bounds retained
outside that refresh, even if the old archive contained retired rows. -/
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

open BucketMemory.Native.Historical (Endpoints)

def Coverage (c : Config) (h : Rows 6) (epoch : Epoch) (fb : Row) (p : ℕ) :=
  ∀i,c.active i → i≠p → ∃y n,i=y.1 ∧ Seat c h fb y n ∧ epoch.tree.extents i=Sentinels.Symbolic.self 0 y

def Catalog (c : Config) (h : Rows 6) (epoch : Epoch) (fb : Row) :=
  ∀i,epoch.db.links.canonical.owner i≠none → Endpoints c.registry c.extra fb c.tag h (names c.tag epoch.bounds) i

theorem Catalog.mono (all_ : Catalog c h epoch fb) (keep : Preserves h k) : Catalog c k epoch fb :=
  fun i hi => (all_ i hi).mono keep

theorem Coverage.mono (all_ : Coverage c h epoch fb root) (keep : Preserves h k) : Coverage c k epoch fb root := by
  intro i hi ne
  obtain ⟨y,n,rfl,seat,ext_⟩ := all_ i hi ne
  exact ⟨y,n,rfl,seat.mono keep,ext_⟩

theorem leaf_extent {y : Child} {n : ℕ}
    (old : Archive c h m epoch q fb) (seat : Seat c source fb y n)
    (prior : Preserves source h) (after : Preserves source k)
    (op : PairPage.Opaque (Arena.project k) (c.area m)) :
    Enrol.Extent c.tag k (mask k (c.area m)) fb (m (c.page y.1)).header (Sentinels.Symbolic.self 0 y) := by
  obtain ⟨p,e,row,l,b,hd,edge,hit,_⟩ := old.limits _ seat.live
  obtain ⟨page_,rd,addr,_⟩ := (old.index.joint.fleet.slots _ (old.index.joint.allocated _ seat.live)).ports
  obtain ⟨a,s,t,⟨_,read,top⟩,⟨_,head,ptr⟩,⟨_,lhs,low⟩,⟨_,rhs,high⟩,lo,hi,lvalid,hvalid⟩ :=
    (seat.tip (Locate.addr c 0) (fun _ => n) rfl rfl).get
  obtain rfl := Option.some.inj ((NavigationSpliceRepack.projected prior _ _ read).symm.trans (LeafPage.data rd))
  have eq : a=(m (c.page y.1)).header := Word.ptr.inj (top.symm.trans addr)
  subst a
  obtain rfl := Option.some.inj ((NavigationSpliceRepack.projected prior _ _ head).symm.trans (LeafPage.data hd))
  have eq : s=e := Word.ptr.inj (ptr.symm.trans edge)
  subst s
  obtain rfl := Option.some.inj (lhs.symm.trans rhs)
  have off := Finset.disjoint_left.mp old.apart (Finmap.mem_of_lookup_eq_some hit)
  have later := NavigationSpliceRepack.projected after
  obtain ⟨v,lookup,same⟩ := LeafPage.Numeric.physical (later _ _ head)
  obtain ⟨w,kept,rfl⟩ := LeafPage.Numeric.physical (later _ _ lhs)
  have clean : (mask k (c.area m)).lookup e=some w := by rw [PairPage.mask_lookup,ite_eq_right off,kept]
  refine ⟨v,e,w,n,t,lookup,(congrFun same 3).trans ptr,clean,low,high,⟨?_,lvalid⟩,⟨?_,hvalid⟩⟩
  · rw [mask_project];exact op.cut (lo.mono later)
  · rw [mask_project];exact op.cut (hi.mono later)

def reopen (c : Config) (p : ℕ) : Config := {c with root:=.ptr (c.page p)}
def stamped (epoch : Epoch) (z : Parent) : Epoch := {epoch with
    tree := ⟨.live 1 z,epoch.tree.fresh,Function.update epoch.tree.extents z.1 (Sentinels.Symbolic.self 1 z)⟩}

theorem restore_extent {p : ℕ} {site : Sentinels.Symbolic.Site}
    (ext_ : Enrol.Extent c.tag (mask k (images c m)) (mask (mask k (images c m)) (c.area m)) fb p site) :
    Enrol.Extent c.tag k (mask k (c.area m)) fb p site := by
  rw [mask_twice (images_inside c m)] at ext_
  obtain ⟨row,e,z,x,y,rd,tail⟩ := ext_
  exact ⟨row,e,z,x,y,mask_keep _ _ _ _ rd,tail⟩

theorem rebuild (old : Archive c h m epoch q fb) (active : c.active z.1)
    (data : ResidentRoot c m (mask k (images c m)) fb z f side left_ right_)
    (joint : Joint c.registry c.extra c.pages c.page c.point k epoch.db.links m) (pub : Public c k)
    (term : Coverage c source epoch fb z.1) (prior : Preserves source h) (after : Preserves source (mask k (images c m)))
    (payload : Catalog c (mask k (c.area m)) epoch fb) :
    let post := reopen c z.1
    let target := stamped epoch z
    Archive post k m target (mask k (c.area m)) fb ∧
      Stream.Stable post k m target fb (.ptr side) := by
  let post := reopen c z.1
  let target := stamped epoch z
  let g := mask k (images c m)
  have clean := closed (c:=c) joint pub
  have safe : Closed post m g := ⟨clean.allocated,clean.guarded,clean.shield⟩
  have looked : ResidentRoot post m g fb z f side left_ right_ :=
    ⟨data.link,data.nav,data.base,fun e he => by
      obtain ⟨y,rfl,seat⟩ := data.children e he
      exact ⟨y,rfl,seat.live,seat.page,seat.use⟩⟩
  have route_ : Routing post g m target := looked.routing safe active rfl rfl
  have route : Routing post k m target := by
    obtain ⟨r,dir,keep,off⟩ := route_.rows
    exact ⟨⟨r,dir,fun _ _ rd => NavigationSpliceRepack.projected (mask_keep _ _) _ _ (keep _ _ rd),off⟩,route_.active⟩
  have stable : Stream.Stable post k m target fb (.ptr side) := by
    obtain ⟨d,idx,keep,off⟩ := (looked.stable (epoch:=target) safe active rfl).footprint
    exact ⟨d,idx,fun _ _ rd => mask_keep _ _ _ _ (keep _ _ rd),off⟩
  refine ⟨⟨⟨route,joint,old.index.aligned,old.index.valid,old.index.distinct,old.index.bound⟩,
    old.dense,old.fallback,mask_keep _ _,?_,payload,?_⟩,stable⟩
  · rw [mask_keys];exact Finset.sdiff_disjoint
  · intro i hi
    change Enrol.Extent c.tag k (mask k (c.area m)) fb (m (c.page i)).header
      (Function.update epoch.tree.extents z.1 (Sentinels.Symbolic.self 1 z) i)
    by_cases eq : i=z.1
    · rw [eq,Function.update_self]
      exact restore_extent (c:=c) (m:=m) (data.site (closed joint pub))
    obtain ⟨y,n,rfl,seat,ext_⟩ := term i hi eq
    rw [Function.update_of_ne eq,ext_]
    exact restore_extent (c:=c) (m:=m) (leaf_extent old seat prior after safe.shield)

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

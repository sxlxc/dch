module

public import DCH.Hull.ChartBucketFitSplice
import Mathlib.Tactic

/-! Make the old immutable footprint maximal before allocation. This
forces registration to avoid the occupied parent arenas. Recover
line payload words from the common physical descriptor and lane. -/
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

def frozen (c : Config) (m : Fleet) (h : Rows 6) := mask h (c.area m)

theorem widen (old : Archive c h m epoch q fb) :
    Archive c h m epoch (frozen c m h) fb ∧ Preserves q (frozen c m h) := by
  have kept : Preserves q (frozen c m h) := by
    intro j row rd
    have off := Finset.disjoint_left.mp old.apart (Finmap.mem_of_lookup_eq_some rd)
    rw [frozen,PairPage.mask_lookup,ite_eq_right off,old.reads _ _ rd]
  have off : Disjoint (frozen c m h).keys (c.area m) := by rw [frozen,mask_keys];exact Finset.sdiff_disjoint
  exact ⟨Enrol.enlarge old (mask_keep _ _) kept off,kept⟩

theorem transfer {i} (old : Archive c h m epoch q fb)
    (now : Archive post k b (terminal epoch x) q' fb) (live : c.line i) (after : post.line i)
    (same : post.registry.nodes.address (.line i)=c.registry.nodes.address (.line i))
    (before : Preserves h k) :
    post.extra .actual (.line i) 0=c.extra .actual (.line i) 0 ∧
    post.extra .actual (.line i) 1=c.extra .actual (.line i) 1 := by
  obtain ⟨_,rd,links⟩ := old.index.joint.registry.descriptors _ live
  obtain ⟨_,hit,other⟩ := now.index.joint.registry.descriptors _ after
  rw [same] at hit
  obtain rfl := Option.some.inj (hit.symm.trans (before _ _ rd))
  have ptr := Word.ptr.inj ((other .actual).symm.trans (links .actual))
  have lo := old.index.joint.registry.lanes .actual _ live
  have hi := now.index.joint.registry.lanes .actual _ after
  change k.lookup (post.registry.link .actual (.line i))=some _ at hi
  rw [ptr] at hi
  have lane := Option.some.inj (hi.symm.trans (before _ _ lo))
  exact ⟨congrFun lane 4,congrFun lane 5⟩

theorem catalog_added (old : Archive c h m epoch q fb)
    (now : Archive post k b (terminal epoch x) q' fb) (cont : Continuation c post q q' fb)
    (before : Preserves h k) (keys_ : Catalog c source epoch fb) :
    Catalog post source (terminal epoch x) fb := by
  intro i own
  have live := (old.split_keys i own).1
  obtain ⟨low,high⟩ := transfer old now live ((cont.line _).mpr live) (cont.labels _ live) before
  obtain ⟨l,r,u,v,lk,rk⟩ := (keys_ i own).keys
  refine ⟨l,r,low.trans u,high.trans v,?_,?_⟩
  · rw [cont.tag];exact lk
  · rw [cont.tag];exact rk

theorem private_added {p} (t : Table c h source fb z a) (old : Private c m p a)
    (page : c.page z.1=p) (now : Archive post k b (terminal epoch x) q' fb)
    (keep : Preserves (frozen c m h) q') : Private post b p a := by
  subst p
  intro i mem ne diff hit
  have off : i∉c.area m := fun inside => old _ inside ne diff hit
  have read : i∈(frozen c m h).keys := by
    rw [frozen,mask_keys]
    exact Finset.mem_sdiff.mpr ⟨t.live _ hit,off⟩
  exact Finset.disjoint_left.mp now.apart (Payload.kept keep read) mem

structure Ready (c : Config) (m : Fleet) (h : Rows 6) (epoch : Epoch) (fb : Row) (source : Rows 6)
    (z : Parent) (a : Layout) (w : Word) : Prop where
  root_ : epoch.tree.root=.live 1 z
  ptr : c.root=.ptr (c.page z.1)
  archive : Archive c h m epoch (frozen c m h) fb
  stable : Stream.Stable c h m epoch fb w
  edge : Held (Arena.project h) a.header 3 w
  pub : Public c h
  tab : Table c h source fb z a
  contents : Contains h a (c.page z.1) (m (c.page z.1))
  header : a.header=(m (c.page z.1)).header
  safe : Private c m (c.page z.1) a
  term : Coverage c (masked a (c.page z.1) h (images c m)) epoch fb z.1
  align : Aligned c (masked a (c.page z.1) h (images c m)) fb z a
  tip : ∀i,Shield.marker h a.descriptor=some (.ptr i) → i∉images c m
  keys_ : Catalog c source epoch fb
  payload : Preserves source (frozen c m h)

variable {w : Word}

theorem Ready.active (old : Ready c m h epoch fb source z a w) : c.active z.1 :=
  old.archive.index.routing.active _ (by rw [old.root_];exact List.mem_cons_self)

theorem Ready.page (old : Ready c m h epoch fb source z a w) :
    ∃row p,h.lookup (c.page z.1)=some row ∧ row 0=.ptr p ∧ row 4=.ptr (c.registry.nodes.address (.head z.1)) := by
  obtain ⟨row,rd,back⟩ := old.stable.index.links z.1 (by rw [old.root_];exact List.mem_cons_self)
  obtain ⟨_,dir,kept,_⟩ := old.archive.index.routing.rows
  rw [old.root_,Root.named] at dir
  obtain ⟨_,_,p,hit,ptr,_⟩ := dir
  obtain rfl := Option.some.inj ((kept _ _ hit).symm.trans (LeafPage.data rd))
  exact ⟨row,p,rd,ptr,back⟩

theorem Ready.seat (old : Ready c m h epoch fb source z a w) (x : Leaf) :
    ∃l,Seat c h fb (site c x z).entry.data l := by
  obtain ⟨_,_,_,_,_,⟨y,eq,seat,_⟩,_⟩ := cut old.tab x
  have same : (site c x z).entry.data.1=y.1 := congrArg (fun e => e.data.1) eq
  have key : Key.named c.tag (site c x z).entry.data.2=Key.named c.tag y.2 :=
    congrArg (fun e => e.data.2) eq
  obtain ⟨live,pg,use⟩ := seat.mono (a.subset _ _)
  refine ⟨a.slot y.1,?_,?_,?_⟩
  · rw [same];exact live
  · rw [same];exact pg
  · rw [same]
    exact ⟨fun {_} addr slot p arg_ cell => by rw [key];exact use.bound addr slot p arg_ cell,use.closed⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

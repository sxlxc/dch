module

public import DCH.Hull.ChartBucketFitPageShift
import Mathlib.Tactic

/-! A projected terminal reads its own page, the fourth field of its
secondary header, and the immutable sidecar and keys. Retain the
polymorphic bound and terminal reference required by repacking. -/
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

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


namespace PageMotion
variable {page_ : ℕ} (mv : PageMotion c m h epoch fb page_ a e' b k out)
include mv

theorem memory : PageEditMachine.Kept
    (mask (Arena.project (masked a page_ h (images c m))) (hidden c m))
    (Arena.project (masked a page_ k (images c b))) := by
  rw [←mask_project]
  exact NavigationSpliceRepack.projected mv.usable

theorem page {p f value} (member : p∈c.pages)
    (old : Held (Arena.project (masked a page_ h (images c m))) p f value) :
    Held (Arena.project (masked a page_ k (images c b))) p f value := by
  obtain ⟨row,rd,ptr⟩ := old
  obtain ⟨v,hit,rfl⟩ := LeafPage.Numeric.physical rd
  exact ⟨_,LeafPage.data ((mv.outside (Finmap.mem_of_lookup_eq_some hit)
    (mv.step.pages _ member)).trans hit),ptr⟩

theorem link {p i side} (member : p∈c.pages)
    (first : Held (Arena.project (masked a page_ h (images c m))) p 1 (.ptr i))
    (old : Held (Arena.project (masked a page_ h (images c m))) i 3 (.ptr side)) :
    Held (Arena.project (masked a page_ k (images c b))) i 3 (.ptr side) := by
  obtain ⟨row,rd,ptr⟩ := first
  obtain ⟨v,hit,edge,_⟩ := (mv.archive.index.joint.fleet.slots _ member).ports
  have lift : Preserves (masked a page_ h (images c m)) h :=
    fun _ _ rd => a.subset _ _ _ _ (mask_keep _ _ _ _ rd)
  obtain rfl := Option.some.inj ((NavigationSpliceRepack.projected lift _ _ rd).symm.trans (LeafPage.data hit))
  have eq : i=(m p).header := Word.ptr.inj (ptr.symm.trans edge)
  subst i
  obtain ⟨row,look,link⟩ := old
  obtain ⟨orig,read,rfl⟩ := LeafPage.Numeric.physical look
  obtain ⟨now,new_,same,_⟩ := mv.headers member (lift _ _ read)
  have free := off (Finmap.mem_of_lookup_eq_some (mask_keep _ _ _ _ read))
  have current : (masked a page_ k (images c b)).lookup (m p).header=some now := by
    rw [masked,mask_lookup,ite_eq_right (mv.header_off member),a.outside _ _ free,new_]
  exact ⟨_,LeafPage.data current,same.trans link⟩

theorem bounds {α : Type} {addr slot_ : α→ℕ} {node : Item α}
    (live : c.active j) (where_ : addr node.data=c.page j)
    (bound : NavigationBuildMachine.Bounds addr slot_ fb c.tag
      (Arena.project (masked a page_ h (images c m))) node) :
    NavigationBuildMachine.Bounds addr slot_ fb c.tag
      (Arena.project (masked a page_ k (images c b))) node := by
  have member := mv.archive.index.joint.allocated _ live
  have base := mv.lower
  have keep := mv.memory
  obtain ⟨i,s,t,first,second,lo,hi,lk,rk,valid,other⟩ := bound.get
  have initial : Held _ (c.page j) 1 (.ptr i) := where_ ▸ first
  have at_ := mv.link member initial second
  have side : s∉c.area m := by
    obtain ⟨p,e,row,l,b,hd,edge,hit,_⟩ := mv.archive.limits _ live
    obtain ⟨r,rd,ptr⟩ := initial
    obtain ⟨v,read,here,_⟩ := (mv.archive.index.joint.fleet.slots _ member).ports
    have lift : Preserves (masked a page_ h (images c m)) h :=
      fun _ _ rd => a.subset _ _ _ _ (mask_keep _ _ _ _ rd)
    have up := NavigationSpliceRepack.projected lift
    obtain rfl := Option.some.inj ((up _ _ rd).symm.trans (LeafPage.data read))
    have eq : i=(m (c.page j)).header := Word.ptr.inj (ptr.symm.trans here)
    rw [eq] at second
    have same := Up.descriptor (second.mono up) ⟨_,LeafPage.data hd,edge⟩
    exact same.symm ▸ Finset.disjoint_left.mp mv.archive.apart (Finmap.mem_of_lookup_eq_some hit)
  have no : s∉hidden c m := fun h => side (Finset.mem_sdiff.mp h).1
  obtain ⟨r,rd,lv⟩ := lo
  obtain ⟨r',rd',hv⟩ := hi
  refine ⟨?_,i,s,t,?_,at_,⟨r,keep _ _ (by rw [mask_lookup,ite_eq_right no,rd]),lv⟩,
    ⟨r',keep _ _ (by rw [mask_lookup,ite_eq_right no,rd']),hv⟩,(base.shield.cut lk).mono keep,
    (base.shield.cut rk).mono keep,valid,other⟩
  · intro e mem
    obtain rfl := (List.mem_singleton.mp mem).symm
    obtain ⟨v,d,hit,ptr,ref⟩ := bound.indexed _ List.mem_cons_self
    refine ⟨v,d,?_,ptr,(base.ref ref).mono keep⟩
    apply keep
    have present : addr node.data∉hidden c m := fun mem => (Finset.mem_sdiff.mp mem).2 (where_.symm ▸ member)
    rw [mask_lookup,ite_eq_right present];exact hit
  · rw [where_];exact mv.page member initial

theorem seat (old : Seat c (masked a page_ h (images c m)) fb y n) :
    Seat (atExtra c e') (masked a page_ k (images c b)) fb y n := by
  have member := mv.archive.index.joint.allocated _ old.live
  obtain ⟨v,read,top,back⟩ := old.page
  have base := mv.lower
  have keep := mv.memory
  refine ⟨old.live,⟨v,(mv.outside (Finmap.mem_of_lookup_eq_some read)
    (mv.step.pages _ member)).trans read,top,back⟩,?_,?_⟩
  · intro α addr label node where_ cell
    have bound := old.use.bound addr label node where_ cell
    exact mv.bounds old.live where_ bound
  · obtain ⟨_,_,_,_,_,_,_,cut,_⟩ :=
      (old.tip (Locate.addr c 0) (fun _ => n) rfl rfl).get
    exact (base.shield.hold cut old.use.closed).mono keep

theorem located (old : Located c (masked a page_ h (images c m)) fb a.slot p e) :
    Located (atExtra c e') (masked a page_ k (images c b)) fb a.slot p e := by
  obtain ⟨y,rfl,seat,ptr⟩ := old
  exact ⟨y,rfl,mv.seat seat,mv.page (mv.archive.index.joint.allocated _ seat.live) ptr⟩


end PageMotion

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

module

public import DCH.Hull.ChartBucketFitPageSeat
import Mathlib.Tactic

/-! The parent descriptor has a permanent terminal outside both
routing arenas. A secondary edit may replace all chart rows, but it
preserves this terminal and the two arena ownership lists. -/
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


def vault (a : Layout) (h : Rows 6) := Arena.clearedRows (externalHeap h a.children) a.ordinary

theorem exposed {row} (rd : (vault a h).lookup j=some row) :
    j∉a.ordinary ∧ j∉cells a.children ∧ h.lookup j=some row := by
  have hit := alive (Finmap.mem_of_lookup_eq_some rd)
  exact ⟨hit.2,(alive hit.1).2,localKept _ _ _ _ (localKept _ _ _ _ rd)⟩

theorem expose {j} (first : j∉a.ordinary) (second : j∉cells a.children) (h : Rows 6) :
    (vault a h).lookup j=h.lookup j := by
  simp [vault,externalHeap,Arena.clearedRows_lookup,first,second]

namespace PageMotion
variable {page_ : ℕ} (mv : PageMotion c m h epoch fb page_ a e' b k out)
include mv

theorem resident : page_∈c.pages := mv.member

theorem pegs : page_∉a.ordinary ∧ page_∉cells a.children ∧
    a.header∉a.ordinary ∧ a.header∉cells a.children := by
  obtain ⟨_,read,_⟩ := mv.contents.base.ports
  obtain ⟨_,hit,_⟩ := mv.contents.base.header
  obtain ⟨p,q,_⟩ := exposed (a:=a) (h:=h) read
  obtain ⟨r,s,_⟩ := exposed (a:=a) (h:=h) hit
  exact ⟨p,q,r,s⟩

theorem steady {i} (inside : i∈a.mask page_) (not_head : i≠a.header) :
    k.lookup i=h.lookup i := by
  by_cases eq : i=page_
  · subst i;exact mv.step.pages _ mv.resident
  exact mv.step.frame.rows _ (mv.live _ inside) (fun h => mv.safe _ h eq not_head inside)

theorem spine : Spine k a.children := by
  refine ⟨mv.spine_.unique,mv.spine_.chain.move ?_⟩
  intro x hx
  have mem : x.address∈cells a.children := List.mem_map_of_mem hx
  apply mv.steady (by simp [Layout.mask,mem])
  exact fun eq => mv.pegs.2.2.2 (eq ▸ mem)

theorem receipt : NavigationRetirement.Owned (externalHeap k a.children) a.descriptor a.ordinary := by
  apply mv.contents.receipt.move
  · simp only [externalHeap,Arena.clearedRows_lookup,mv.descriptor]
  · intro i hi
    have same := mv.steady (i:=i) (by simp [Layout.mask,hi]) (fun eq => mv.pegs.2.2.1 (eq ▸ hi))
    simp only [externalHeap,Arena.clearedRows_lookup,same]

theorem history : NavigationRetirement.Owned (vault a k) a.header a.history := by
  obtain ⟨orig,read,link⟩ := mv.contents.nav.head
  obtain ⟨_,_,hit⟩ := exposed (a:=a) (h:=h) read
  rw [mv.header] at hit
  obtain ⟨next,rd,_,same⟩ := mv.headers mv.resident hit
  rw [←mv.header] at rd
  refine ⟨NavigationRetirement.Managed.move mv.contents.nav.managed ?_,next,
    (expose mv.pegs.2.2.1 mv.pegs.2.2.2 k).trans rd,same.trans link⟩
  intro i hi
  have no : i≠a.header := fun eq => mv.contents.external.2.1 (eq ▸ hi)
  have keep := mv.steady (i:=i) (by simp [Layout.mask,hi]) no
  simp only [vault,externalHeap,Arena.clearedRows_lookup,keep]

theorem image_free {i} (hi : i∈(b page_).image.rows) :
    i∉a.mask page_ := by
  have mem : i∈images c b := Finset.mem_biUnion.mpr ⟨_,mv.resident,hi⟩
  apply mv.clean _ (images_inside _ _ mem)
  · exact fun eq => mv.page_off mv.resident (eq ▸ mem)
  · rw [mv.header];exact fun eq => mv.header_off mv.resident (eq ▸ mem)

theorem base : SecondaryHeader.At (vault a k) page_ a.header
    (b page_).image (b page_).history := by
  have full := mv.step.joint.fleet.slots _ mv.resident
  rw [mv.step.headers,←mv.header] at full
  refine NavigationRetirement.base_move full (expose mv.pegs.1 mv.pegs.2.1 _)
    (expose mv.pegs.2.2.1 mv.pegs.2.2.2 _) ?_
  intro i hi
  have free := mv.image_free hi
  simp only [Layout.mask,List.mem_cons,List.mem_append,not_or] at free
  exact expose free.2.2.2.1.2 free.2.2.2.2 _

theorem tip : NavigationCommit.ParentTip (vault a k) page_ a.descriptor a.header a.history
    (b page_).image ∧ ∀i,Shield.marker k a.descriptor=some (.ptr i) → i∉images c b := by
  have tip_ := mv.contents.tip
  obtain ⟨page,read,ptr⟩ := tip_.field
  obtain ⟨desc,idx,dr,branch,zero,entry⟩ := tip_.descriptor
  obtain ⟨op,cp,pr⟩ := exposed (a:=a) (h:=h) read
  obtain ⟨od,cd,saved⟩ := exposed (a:=a) (h:=h) dr
  have mark : Shield.marker h a.descriptor=some (.ptr idx) := by simp [Shield.marker,saved,branch]
  rw [←NavigationSpliceRepack.projectedCore] at entry
  obtain ⟨full,rd,eq⟩ := LeafPage.Numeric.physical entry
  have hide : (masked a page_ h (images c m)).lookup idx=some full := by
    rw [masked,mask_lookup,ite_eq_right (mv.tip_ idx mark)];exact rd
  have shape := LeafPage.data hide
  rw [eq] at shape
  have active := mv.memory _ _ (mv.lower.terminal shape rfl rfl)
  have keep := NavigationSpliceRepack.projected (mask_keep (a.kept page_ k) (images c b))
  refine ⟨⟨⟨page,(expose op cp _).trans ((mv.step.pages _ mv.resident).trans pr),ptr⟩,
    ⟨desc,idx,(expose od cd _).trans (mv.descriptor.trans saved),branch,zero,?_⟩,
    tip_.distinct,tip_.external.1,tip_.external.2.1,?_⟩,?_⟩
  · rw [←NavigationSpliceRepack.projectedCore];exact keep _ _ active
  · intro hi
    exact mv.image_free hi (by simp [Layout.mask])
  · intro i hit
    rw [Shield.marker,mv.descriptor,saved,Option.map_some] at hit
    obtain rfl := Word.ptr.inj (branch.symm.trans (Option.some.inj hit))
    exact mv.shift (Finmap.mem_of_lookup_eq_some (a.subset _ _ _ _ rd)) (mv.tip_ idx mark)

theorem replaced : Contains k a page_ (b page_) := by
  refine ⟨mv.receipt,mv.base,mv.history,⟨mv.contents.external.1,mv.contents.external.2.1,?_⟩,mv.tip.1⟩
  intro i hi mem
  exact mv.image_free hi (by simp [Layout.mask,mem])

end PageMotion

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

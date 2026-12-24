module

public import DCH.Hull.ChartBucketFitReady
import Mathlib.Tactic

/-! Characterise the rows of the mutable page table that survive
a native bucket transition. All historical cells outside the joint
area persist, even if the edit recycles secondary tree addresses. -/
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


/-- The local page and an arbitrary secondary transition of its fleet.
No assumption about the height, the root, or the entries of this page
is needed to preserve its ownership. -/
structure PageMotion (c : Config) (m : Fleet) (h : Rows 6) (epoch : Epoch) (fb : Row)
    (page_ : ℕ) (a : Layout) (e' : Extras) (b : Fleet) (k : Rows 6) (out : Epoch) : Prop where
  archive : Archive c h m epoch (frozen c m h) fb
  pub : Public c h
  member : page_∈c.pages
  contents : Contains h a page_ (m page_)
  header : a.header=(m page_).header
  safe : Private c m page_ a
  tip_ : ∀i,Shield.marker h a.descriptor=some (.ptr i) → i∉images c m
  spine_ : Spine h a.children
  head : ∃row,h.lookup a.descriptor=some row ∧ row 4=NavigationChildren.start a.children
  step : (atExtra c e').step h k m b out.db

namespace PageMotion
variable {page_ : ℕ} (mv : PageMotion c m h epoch fb page_ a e' b k out)
include mv

theorem live : ∀i∈a.mask page_,i∈h.keys := real mv.contents mv.spine_ mv.head

theorem unchanged : frozen c b k=frozen c m h := by
  apply Finmap.ext_lookup;intro i
  have eq : (frozen c b k).keys=(frozen c m h).keys := by
    rw [frozen,frozen,mask_keys,mask_keys];exact mv.step.frame.keys
  by_cases hit : i∈(frozen c m h).keys
  · rw [frozen,mask_keys] at hit
    obtain ⟨hi,free⟩ := Finset.mem_sdiff.mp hit
    have off : i∉c.area b := mv.step.frame.free hi free
    rw [frozen,frozen,mask_lookup,mask_lookup,ite_eq_right free,ite_eq_right off]
    exact mv.step.frame.rows _ hi free
  · have miss : i∉(frozen c b k).keys := by rwa [eq]
    rw [Finmap.lookup_eq_none.mpr miss,Finmap.lookup_eq_none.mpr hit]

theorem public_ : Public c k := by
  intro j hj
  rw [mv.step.pages _ hj];exact mv.pub _ hj

theorem clean : Private c b page_ a := by
  intro i mem ne diff hit
  have free : i∉c.area m := fun h => mv.safe _ h ne diff hit
  exact mv.step.frame.free (mv.live _ hit) free mem

theorem descriptor : k.lookup a.descriptor=h.lookup a.descriptor := by
  have ptr := mv.contents.tip
  have outside : a.descriptor∉c.area m := fun hi => mv.safe _ hi ptr.distinct ptr.external.1
    (by simp [Layout.mask])
  exact mv.step.frame.rows _ (mv.live _ (by simp [Layout.mask])) outside

theorem headers {p} (hp : p∈c.pages) {row} (rd : h.lookup (m p).header=some row) :
    ∃new,k.lookup (m p).header=some new ∧ new 3=row 3 ∧ new 5=row 5 := by
  obtain ⟨new,hit,_⟩ := (mv.step.joint.fleet.slots _ hp).header
  rw [mv.step.headers] at hit
  have same := mv.step.extents _ hp
  rw [hit,rd] at same
  exact ⟨new,hit,congrArg Prod.fst (Option.some.inj same),congrArg Prod.snd (Option.some.inj same)⟩

theorem header_off {p} (hp : p∈c.pages) : (m p).header∉images c b := by
  intro mem
  apply (images_off (c:=atExtra c e') mv.step.joint mem hp).2
  exact (mv.step.headers _).symm

theorem page_off {p} (hp : p∈c.pages) : p∉images c b :=
  fun mem => (images_off (c:=atExtra c e') mv.step.joint mem hp).1 rfl

theorem shift {j} (live : j∈h.keys) (old : j∉images c m) : j∉images c b := by
  by_cases free : j∈c.area m
  · rcases Finset.mem_union.mp free with slots|reg_
    · obtain ⟨p,hp,mem⟩ := Finset.mem_biUnion.mp slots
      rcases Finset.mem_insert.mp mem with rfl|more
      · exact mv.page_off hp
      rcases Finset.mem_insert.mp more with rfl|image
      · exact mv.header_off hp
      · exact False.elim (old (Finset.mem_biUnion.mpr ⟨p,hp,image⟩))
    · intro mem
      obtain ⟨p,hp,used⟩ := Finset.mem_biUnion.mp mem
      exact Finset.disjoint_left.mp mv.step.joint.apart reg_ (Finset.mem_biUnion.mpr
        ⟨p,hp,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem used)⟩)
  · exact fun inside => mv.step.frame.free live free (images_inside _ _ inside)

theorem outside {j} (live : j∈(masked a page_ h (images c m)).keys)
    (same : k.lookup j=h.lookup j) :
    (masked a page_ k (images c b)).lookup j=(masked a page_ h (images c m)).lookup j := by
  rw [masked,mask_keys] at live
  obtain ⟨mem,free⟩ := Finset.mem_sdiff.mp live
  have off_ := off mem
  have new_ := mv.shift (Payload.kept (a.subset _ _) mem) free
  rw [masked,masked,mask_lookup,mask_lookup,ite_eq_right free,ite_eq_right new_,a.outside _ _ off_,a.outside _ _ off_,same]

theorem usable : Preserves (mask (masked a page_ h (images c m)) (hidden c m))
    (masked a page_ k (images c b)) := by
  intro j row rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i free
  have live := Finmap.mem_of_lookup_eq_some rd
  apply (mv.outside live _).trans rd
  by_cases page : j∈c.pages
  · exact mv.step.pages _ page
  · have mem := Payload.kept (a.subset _ _) (Payload.kept (mask_keep _ _) live)
    exact mv.step.frame.rows _ mem (fun inside => free (Finset.mem_sdiff.mpr ⟨inside,page⟩))

theorem lower : Guarded (Arena.project (masked a page_ h (images c m))) (hidden c m) := by
  have safe := (closed mv.archive.index.joint mv.pub).guarded
  have keep := NavigationSpliceRepack.projected (smaller a page_ h (images c m))
  exact ⟨fun _ hi _ rd => safe.shield _ hi _ (keep _ _ rd),
    fun _ hi _ rd => safe.clear _ hi _ (keep _ _ rd),
    fun _ hi _ rd _ ptr _ hit => safe.link _ hi _ (keep _ _ rd) _ ptr _ (keep _ _ hit)⟩


end PageMotion

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

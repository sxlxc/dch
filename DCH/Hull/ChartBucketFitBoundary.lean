module

public import DCH.Hull.ChartBucketFitEnlarge
import Mathlib.Tactic

/-! Extract the writable page table after removing a caller frame.
The ownership lists, secondary image and public tip are restricted
separately, including the extra word addressed by the tip. -/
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


structure Boundary (c : Config) (m : Fleet) (h : Rows 6) (epoch : Epoch) (fb : Row) (q : Rows 6)
    (z : Parent) (a : Layout) (w : Word) (A : Finset ℕ) : Prop where
  old : Ready c m h epoch fb q z a w
  area : ∀i∈c.area m,i∉A
  private_ : ∀i∈a.mask (c.page z.1),i∉A
  source : ∀i∈q.keys,i∉A
  tip : ∀i,Shield.marker h a.descriptor=some (.ptr i) → i∉A
  term : Coverage c (masked a (c.page z.1) (mask h A) (images c m)) epoch fb z.1
  align : Aligned c (masked a (c.page z.1) (mask h A) (images c m)) fb z a

theorem lookup_mask {i} {F} (h : Rows F) (hi : i∉A) : (mask h A).lookup i=h.lookup i := by
  rw [mask_lookup,ite_eq_right hi]

namespace Boundary
variable (p : Boundary c m h epoch fb q z a w A)
include p

theorem joint : Joint c.registry c.extra c.pages c.page c.point (mask h A) epoch.db.links m :=
  p.old.archive.index.joint.mono (fun _ hi => lookup_mask _ (p.area _ hi))

theorem spine : Spine (mask h A) a.children := by
  refine ⟨p.old.tab.spine.unique,p.old.tab.spine.chain.move ?_⟩
  intro x hx
  have mem : x.address∈cells a.children := List.mem_map_of_mem hx
  exact lookup_mask _ (p.private_ _ (by simp [Layout.mask,mem]))

theorem descriptor : (mask h A).lookup a.descriptor=h.lookup a.descriptor :=
  lookup_mask _ (p.private_ _ (by simp [Layout.mask]))

omit p in
theorem vault_at {i} (hi : i∉A) : (vault a (mask h A)).lookup i=(vault a h).lookup i := by
  simp only [vault,externalHeap,Arena.clearedRows_lookup,lookup_mask h hi]

theorem contents : Contains (mask h A) a (c.page z.1) (m (c.page z.1)) := by
  have old := p.old.contents
  have page := vault_at (a:=a) (h:=h) (i:=c.page z.1) (p.private_ _ (by simp [Layout.mask]))
  have header := vault_at (a:=a) (h:=h) (i:=a.header) (p.private_ _ (by simp [Layout.mask]))
  have desc := vault_at (a:=a) (h:=h) (i:=a.descriptor) (p.private_ _ (by simp [Layout.mask]))
  refine ⟨old.receipt.move ?_ ?_, NavigationRetirement.base_move old.base page header ?_,
    old.nav.move header ?_,old.external,?_⟩
  · simp only [externalHeap,Arena.clearedRows_lookup,p.descriptor]
  · intro i hi
    have eq := lookup_mask h (p.private_ i (by simp [Layout.mask,hi]))
    simp only [externalHeap,Arena.clearedRows_lookup,eq]
  · intro i hi
    have member : c.page z.1∈c.pages := p.old.archive.index.joint.allocated _ p.old.active
    exact vault_at (a:=a) (h:=h) (p.area i (images_inside _ _ (Finset.mem_biUnion.mpr ⟨_,member,hi⟩)))
  · exact fun i hi => vault_at (a:=a) (h:=h) (p.private_ i (by simp [Layout.mask,hi]))
  · obtain ⟨row,rd,ptr⟩ := old.tip.field
    obtain ⟨v,k,read,branch,zero,entry⟩ := old.tip.descriptor
    have hit := (exposed (a:=a) (h:=h) read).2.2
    have off := p.tip k (by simp [Shield.marker,hit,branch])
    refine ⟨⟨row,page.trans rd,ptr⟩,⟨v,k,desc.trans read,branch,zero,?_⟩,old.tip.distinct,old.tip.external⟩
    rw [←NavigationSpliceRepack.projectedCore] at entry ⊢
    simp only [Arena.project_lookup,Arena.clearedRows_lookup,externalHeap,lookup_mask h off] at entry ⊢
    exact entry

theorem table : Table c (mask h A) q fb z a := by
  have old := p.old.tab
  obtain ⟨row,rd,ptr⟩ := old.head
  have head : ∃v,(mask h A).lookup a.descriptor=some v ∧ v 4=NavigationChildren.start a.children :=
    ⟨row,p.descriptor.trans rd,ptr⟩
  refine ⟨⟨_,_,p.contents⟩,p.spine,head,old.distinct,old.measured,old.ordinary,old.history,
    real p.contents p.spine head,?_,old.canonical,move p.align (mask_keep _ _)⟩
  intro i v read
  have free := off (Finmap.mem_of_lookup_eq_some (old.keys _ _ read))
  rw [a.outside _ _ free,lookup_mask h (p.source _ (Finmap.mem_of_lookup_eq_some read))]
  exact a.subset _ _ _ _ (old.keys _ _ read)

theorem payload : Preserves q (frozen c m (mask h A)) := by
  intro i row rd
  have kept := p.old.payload _ _ rd
  rw [frozen,mask_lookup] at kept ⊢
  rw [lookup_mask h (p.source i (Finmap.mem_of_lookup_eq_some rd))]
  exact kept

end Boundary

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

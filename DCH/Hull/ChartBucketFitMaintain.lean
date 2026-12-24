module

public import DCH.Hull.ChartBucketFitVault
public import DCH.Hull.ChartBucketFitPageTable
import Mathlib.Tactic

/-! Restore the entire editable representation after a transition
touching bucket ownership, registrations and secondary charts. -/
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

namespace Motion
variable (mv : Motion c m h epoch fb source z a w e' b k out)
include mv

theorem stable : Stream.Stable (atExtra c e') k b out fb w := by
  obtain ⟨d,idx,keep,free⟩ := mv.old.stable.footprint
  have live := Payload.kept keep
  refine ⟨d,⟨?_,?_⟩,?_,?_⟩
  · rw [mv.tree];exact idx.hierarchy
  · rw [mv.tree];exact idx.links
  · intro i row rd
    have hi := Finmap.mem_of_lookup_eq_some rd
    have eq : k.lookup i=h.lookup i := (free i hi).elim (mv.step.pages i) (mv.step.frame.rows i (live hi))
    exact eq.trans (keep _ _ rd)
  · exact fun i hi => (free i hi).imp_right (mv.step.frame.free (live hi))

theorem edge : Held (Arena.project k) a.header 3 w := by
  obtain ⟨v,rd,ptr⟩ := mv.old.edge
  obtain ⟨row,read,rfl⟩ := LeafPage.Numeric.physical rd
  rw [mv.old.header] at read ⊢
  obtain ⟨_,hit,eq,_⟩ := mv.headers mv.resident read
  exact ⟨_,LeafPage.data hit,eq.trans ptr⟩

theorem payload : Preserves source (frozen c b k) := by rw [mv.unchanged];exact mv.old.payload

theorem table : Table (atExtra c e') k source fb z a :=
  mv.pageMotion.table mv.old.tab mv.old.align mv.old.payload

theorem ready (archive : Archive (atExtra c e') k b out (frozen c m h) fb)
    (keys_ : Catalog (atExtra c e') source out fb) :
    Ready (atExtra c e') b k out fb source z a w := by
  rw [←mv.unchanged] at archive
  refine ⟨?_,mv.old.ptr,archive,mv.stable,mv.edge,mv.public_,mv.table,mv.contents,?_,mv.clean,
    mv.coverage,mv.alignment,mv.tip.2,keys_,mv.payload⟩
  · rw [mv.tree,mv.old.root_]
  · exact mv.old.header.trans (mv.step.headers _).symm

end Motion

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

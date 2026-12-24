module

public import DCH.Hull.ChartBucketFitSeat
public import DCH.Hull.ChartBucketFitPageVault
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

namespace Motion
variable (mv : Motion c m h epoch fb source z a w e' b k out)
include mv

theorem resident : c.page z.1∈c.pages :=
  mv.pageMotion.resident

theorem pegs : c.page z.1∉a.ordinary ∧ c.page z.1∉cells a.children ∧
    a.header∉a.ordinary ∧ a.header∉cells a.children :=
  mv.pageMotion.pegs

theorem steady {i} (inside : i∈a.mask (c.page z.1)) (not_head : i≠a.header) :
    k.lookup i=h.lookup i :=
  mv.pageMotion.steady inside not_head

theorem spine : Spine k a.children :=
  mv.pageMotion.spine

theorem receipt : NavigationRetirement.Owned (externalHeap k a.children) a.descriptor a.ordinary :=
  mv.pageMotion.receipt

theorem history : NavigationRetirement.Owned (vault a k) a.header a.history :=
  mv.pageMotion.history

theorem image_free {i} (hi : i∈(b (c.page z.1)).image.rows) :
    i∉a.mask (c.page z.1) :=
  mv.pageMotion.image_free hi

theorem base : SecondaryHeader.At (vault a k) (c.page z.1) a.header
    (b (c.page z.1)).image (b (c.page z.1)).history :=
  mv.pageMotion.base

theorem tip : NavigationCommit.ParentTip (vault a k) (c.page z.1) a.descriptor a.header a.history
    (b (c.page z.1)).image ∧ ∀i,Shield.marker k a.descriptor=some (.ptr i) → i∉images c b :=
  mv.pageMotion.tip

theorem contents : Contains k a (c.page z.1) (b (c.page z.1)) :=
  mv.pageMotion.replaced

end Motion

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

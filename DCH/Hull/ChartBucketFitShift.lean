module

public import DCH.Hull.ChartBucketFitReady
public import DCH.Hull.ChartBucketFitPageShift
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

structure Motion (c : Config) (m : Fleet) (h : Rows 6) (epoch : Epoch) (fb : Row)
    (source : Rows 6) (z : Parent) (a : Layout) (w : Word) (e' : Extras)
    (b : Fleet) (k : Rows 6) (out : Epoch) : Prop where
  old : Ready c m h epoch fb source z a w
  step : (atExtra c e').step h k m b out.db
  tree : out.tree=epoch.tree

namespace Motion
variable (mv : Motion c m h epoch fb source z a w e' b k out)
include mv
theorem pageMotion : PageMotion c m h epoch fb (c.page z.1) a e' b k out :=
  ⟨mv.old.archive,mv.old.pub,mv.old.archive.index.joint.allocated _ mv.old.active,
    mv.old.contents,mv.old.header,mv.old.safe,mv.old.tip,mv.old.tab.spine,mv.old.tab.head,mv.step⟩

theorem unchanged : frozen c b k=frozen c m h :=
  mv.pageMotion.unchanged

theorem public_ : Public c k :=
  mv.pageMotion.public_

theorem clean : Private c b (c.page z.1) a :=
  mv.pageMotion.clean

theorem descriptor : k.lookup a.descriptor=h.lookup a.descriptor :=
  mv.pageMotion.descriptor

theorem headers {p} (hp : p∈c.pages) {row} (rd : h.lookup (m p).header=some row) :
    ∃new,k.lookup (m p).header=some new ∧ new 3=row 3 ∧ new 5=row 5 :=
  mv.pageMotion.headers hp rd

theorem header_off {p} (hp : p∈c.pages) : (m p).header∉images c b :=
  mv.pageMotion.header_off hp

theorem page_off {p} (hp : p∈c.pages) : p∉images c b :=
  mv.pageMotion.page_off hp

theorem shift {j} (live : j∈h.keys) (old : j∉images c m) : j∉images c b :=
  mv.pageMotion.shift live old

theorem outside {j} (live : j∈(masked a (c.page z.1) h (images c m)).keys)
    (same : k.lookup j=h.lookup j) :
    (masked a (c.page z.1) k (images c b)).lookup j=(masked a (c.page z.1) h (images c m)).lookup j :=
  mv.pageMotion.outside live same

theorem usable : Preserves (mask (masked a (c.page z.1) h (images c m)) (hidden c m))
    (masked a (c.page z.1) k (images c b)) :=
  mv.pageMotion.usable

theorem lower : Guarded (Arena.project (masked a (c.page z.1) h (images c m))) (hidden c m) :=
  mv.pageMotion.lower

end Motion

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

module

public import DCH.Hull.ChartBucketFitShift
public import DCH.Hull.ChartBucketFitPageSeat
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

namespace Motion
variable (mv : Motion c m h epoch fb source z a w e' b k out)
include mv

theorem memory : PageEditMachine.Kept
    (mask (Arena.project (masked a (c.page z.1) h (images c m))) (hidden c m))
    (Arena.project (masked a (c.page z.1) k (images c b))) :=
  mv.pageMotion.memory

theorem page {p f value} (member : p∈c.pages)
    (old : Held (Arena.project (masked a (c.page z.1) h (images c m))) p f value) :
    Held (Arena.project (masked a (c.page z.1) k (images c b))) p f value :=
  mv.pageMotion.page member old

theorem header {p i side} (member : p∈c.pages)
    (first : Held (Arena.project (masked a (c.page z.1) h (images c m))) p 1 (.ptr i))
    (old : Held (Arena.project (masked a (c.page z.1) h (images c m))) i 3 (.ptr side)) :
    Held (Arena.project (masked a (c.page z.1) k (images c b))) i 3 (.ptr side) :=
  mv.pageMotion.link member first old

theorem seat (old : Seat c (masked a (c.page z.1) h (images c m)) fb y n) :
    Seat (atExtra c e') (masked a (c.page z.1) k (images c b)) fb y n :=
  mv.pageMotion.seat old

theorem located (old : Located c (masked a (c.page z.1) h (images c m)) fb a.slot p e) :
    Located (atExtra c e') (masked a (c.page z.1) k (images c b)) fb a.slot p e :=
  mv.pageMotion.located old

theorem alignment :
    Aligned (atExtra c e') (masked a (c.page z.1) k (images c b)) fb z a :=
  List.Forall₂.imp (fun _ _ r => mv.located r) mv.old.align

theorem coverage :
    Coverage (atExtra c e') (masked a (c.page z.1) k (images c b)) out fb z.1 := by
  intro i hi ne
  obtain ⟨y,n,rfl,seat,ext_⟩ := mv.old.term i hi ne
  exact ⟨y,n,rfl,mv.seat seat,by rw [mv.tree,ext_]⟩

end Motion

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

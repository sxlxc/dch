module

public import DCH.Hull.ChartBucketFitPageVault
import Mathlib.Tactic

/-! The writable table of any terminal parent survives an image
transition, independently of the higher pages. -/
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
variable (mv : PageMotion c m h epoch fb (c.page z.1) a e' b k out)
include mv

theorem alignment (align : Aligned c (masked a (c.page z.1) h (images c m)) fb z a) :
    Aligned (atExtra c e') (masked a (c.page z.1) k (images c b)) fb z a :=
  List.Forall₂.imp (fun _ _ r => mv.located r) align

theorem table (tab : Table c h source fb z a)
    (align : Aligned c (masked a (c.page z.1) h (images c m)) fb z a)
    (payload : Preserves source (frozen c m h)) :
    Table (atExtra c e') k source fb z a := by
  rw [←mv.unchanged] at payload
  obtain ⟨row,rd,value⟩ := tab.head
  have head : ∃row,k.lookup a.descriptor=some row ∧ row 4=NavigationChildren.start a.children :=
    ⟨row,mv.descriptor.trans rd,value⟩
  refine ⟨⟨_,_,mv.replaced⟩,mv.spine,head,tab.distinct,tab.measured,tab.ordinary,tab.history,
    real mv.replaced mv.spine head,?_,tab.canonical,move (mv.alignment align) (mask_keep _ _)⟩
  intro i v read
  have keep := payload _ _ read
  have free := off (Finmap.mem_of_lookup_eq_some (tab.keys _ _ read))
  exact (a.outside _ k free).trans (mask_keep _ _ _ _ keep)


end PageMotion

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

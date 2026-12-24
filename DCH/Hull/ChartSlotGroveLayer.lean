module

public import DCH.Hull.ChartSlotGroveEntry
public import DCH.Hull.ChartSlotWireCacheIssue
import Mathlib.Tactic

/-! Each visible occurrence carries a pair of downlinks and both locator tables, including the choice of operand. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}

/-- A single step down the visible path consumes two vertical links, from
the extractor to the lower merger, then to the chosen operand. -/
structure Layer (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9) where
  prior : Rows 9
  leftBlock : Block rep
  rightBlock : Block rep
  leftCells : List Merger.Physical.Cell
  rightCells : List Merger.Physical.Cell
  leftNode : ℕ
  rightNode : ℕ
  child : ℕ
  leaf : ℕ
  root : ℕ
  pair : Mounted prior H d leftBlock.lines rightBlock.lines leftCells rightCells
    leftNode rightNode child leaf root
  lhs : Family hs ranks ∅ d prior leftBlock leftNode leftCells
  rhs : Family hs ranks ∅ d prior rightBlock rightNode rightCells
  apart : Disjoint leftBlock.lines rightBlock.lines
  side : Bool
  x : Merger.Physical.Cell
  y : Merger.Physical.Cell
  z : Merger.Physical.Cell
  top : x∈pair.fork.upper
  middle : y∈pair.fork.lower
  selected : z∈Wire.pair leftCells rightCells side
  px : x.point=p
  py : y.point=p
  pz : z.point=p
  fromTop : FingerTree.Code.read H x.addr 5=some (.ptr y.addr)
  fromMiddle : FingerTree.Code.read H y.addr 5=some (.ptr z.addr)
  index : Prepare.Operand.Index.Indexed pair
  balanced : leftBlock.weight=rightBlock.weight

namespace Layer
variable (v : Layer hs ranks d p H)

def nodeOf := if v.side then v.rightNode else v.leftNode
def chosen := if v.side then v.rightBlock else v.leftBlock
def other := if v.side then v.leftBlock else v.rightBlock

theorem selected_tree :
    Family hs ranks ∅ d v.prior v.chosen v.nodeOf (Wire.pair v.leftCells v.rightCells v.side) := by
  unfold chosen nodeOf
  cases h : v.side
  · exact v.lhs
  · exact v.rhs

theorem selected_point : p∈v.chosen.lines := by
  have point : p∈UpperChain v.chosen.lines := by
    rw [←v.selected_tree.current.hull.points];exact List.mem_map.mpr ⟨_,v.selected,v.pz⟩
  exact upperVertices_subset _ (mem_upperChain.mp point)

theorem outside : p∉v.other.lines := by
  have hit := v.selected_point
  unfold chosen at hit
  unfold other
  cases h : v.side <;> rw [h] at hit
  · exact Finset.disjoint_left.mp v.apart hit
  · exact Finset.disjoint_left.mp v.apart.symm hit

theorem top_level : Occurrence H (d.base p) v.root v.x.addr := by
  have here := Wire.current v.pair.parent.level.cells (fun _ h => (v.pair.high _ h).2) v.top
  rw [v.pair.fork.upperHull.handles _ v.top,v.px] at here;exact here

theorem mid_level : Occurrence H (d.base p) v.child v.y.addr := by
  have here := Wire.current v.pair.lowerLevel.level.cells (fun _ h => (v.pair.low _ h).2) v.middle
  rw [v.pair.fork.lowerHull.handles _ v.middle,v.py] at here;exact here

theorem path (below : Vertical v.prior (d.base p) v.nodeOf v.z.addr n) :
    Vertical H (d.base p) v.root v.x.addr (n+2) := by
  have upper := Wire.ancestor v.pair.parent (fun _ h => (v.pair.high _ h).2) v.top
  have lower := Wire.ancestor v.pair.lowerLevel (fun _ h => (v.pair.low _ h).2) v.middle
  have via : Wire.word H v.child (if v.side then 4 else 3)=some (.ptr v.nodeOf) := by
    unfold nodeOf
    cases v.side <;> exact Option.map_eq_some_iff.mpr ⟨_,v.pair.lowerLevel.data,rfl⟩
  exact .push v.top_level upper v.fromTop ((v.pair.location_high v.top).portal false
    (Option.map_eq_some_iff.mpr ⟨_,v.pair.parent.data,rfl⟩))
    (.push v.mid_level lower v.fromMiddle ((v.pair.location_low v.middle).portal v.side via)
      ((Above.extend v.pair.extends_).path below))

end Layer


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove

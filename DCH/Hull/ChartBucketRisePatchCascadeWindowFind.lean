module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowImage
import Mathlib.Tactic

/-! Locate exactly the rows that the catalog update retires, including the correct left exterior. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Merger.Physical.SourceSplice (nextAt)
variable {m : Rows 6} {loc : Point → ℕ} {left_ right_ : List Piece} {b : Piece}

open ChainTree
variable {S : Finset Point} {tree : Catalog.Tree} {h base : ℕ}

def wordAt (loc : Point → ℕ) (p : Option Point) := (p.map fun x => Word.ptr (loc x)).getD .nil

theorem finish_word (loc : Point → ℕ) (ps : List Point) :
    finishAt loc ps=wordAt loc ps.getLast? := by
  simp only [finishAt,cells,nextAt,List.head?_reverse,List.getLast?_map,Option.map_map]
  rfl

theorem find_region (valid : Represents tree S h) (vis : p∈UpperChain S)
    (ready : Tape m loc g (sequence tree))
    (ticket : Linked m head_ 3 (.ptr (g p))) (base : ℕ) (xs : List Point) :
    let z := (Catalog.update tree base h p xs).ret
    p∈z.retired.flatMap Piece.points ∧
      Region m head_ (startAt loc (z.retired.flatMap Piece.points)) (wordAt loc z.left)
        (lineCount z.retired) := by
  have flat : (sequence tree).flatMap Piece.points=UpperChain S := valid.1
  have lt : ((sequence tree).flatMap Piece.points).Pairwise
      (fun a b => a.1<b.1) := by rw [flat];exact upperChain_increasing S
  obtain ⟨b,hit,where_⟩ := List.mem_flatMap.mp (flat ▸ vis)
  obtain ⟨l,r,parts⟩ := List.append_of_mem hit
  obtain ⟨a,left,right⟩ := Border.around l r
  rw [←left,←right] at parts
  let focus : Neighbors3 Piece := ⟨a.prev,b,a.next⟩
  have found : (focusCall (key p) tree).ret=some focus := by
    simpa [focus,a.close.1,a.close.2] using focus_hit parts where_ lt
  obtain ⟨exterior_,_⟩ := exterior a b parts lt
  rw [←points_last] at exterior_
  rw [parts] at ready
  have region := ready.region where_ ticket
  rw [finish_word] at region
  simp only [Catalog.update,found,focus,exterior_]
  refine ⟨?_,region⟩
  exact List.mem_flatMap.mpr ⟨b,by simp,where_⟩

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner

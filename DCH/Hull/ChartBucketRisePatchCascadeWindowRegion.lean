module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowRanges
import Mathlib.Tactic

/-! Derive the physical repair window from the catalog's actual three-piece focus. -/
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

def affected (a : Border) (b : Piece) := a.prev.toList++[b]++a.next.toList
variable {a : Border}

theorem Tape.left (t : Tape m loc g (a.pre++b::a.post)) :
    Left m (edgeAt loc g a.pre) (.ptr (loc b.first)) (edgeAt loc g a.left)
      (startAt loc ((affected a b).flatMap Piece.points)) (lineCount a.prev.toList) := by
  cases eq : a.prev with
  | none =>
    have l := a.leftEdge eq
    simp only [affected,eq,l,Border.pre,Option.toList_none,List.append_nil,List.nil_append,
      List.singleton_append,List.flatMap_cons]
    exact Left.absent rfl
  | some p =>
    have prev : a.pre=a.left++[p] := by rw [Border.pre,eq];rfl
    rw [prev,List.append_assoc,List.singleton_append] at t
    rw [prev,active_edge,show lineCount (some p).toList=p.points.length by simp [lineCount]]
    apply Left.present
    unfold affected
    rw [eq]
    exact t.segment

theorem Tape.region (t : Tape m loc g (a.pre++b::a.post))
    (where_ : p∈b.points) (origin : Linked m head_ 3 (.ptr (g p))) :
    Region m head_ (startAt loc ((affected a b).flatMap Piece.points))
      (finishAt loc (a.left.flatMap Piece.points)) (lineCount (affected a b)) := by
  have right_ := t.reach
  rw [a.close.2] at right_
  refine ⟨edge loc g b,_,_,_,_,_,_,⟨_,origin,t.written b (by simp) _ where_,t.pins b (by simp)⟩,
    right_,t.segment,t.left,finish_chain ..,?_⟩
  simp [affected,lineCount,Nat.add_assoc]

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner

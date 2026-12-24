module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowCapture
import Mathlib.Tactic

/-! Each measured guard denotes a true adjacent edge in the current clipped chain. The array rank in the specification is determined by this edge, even on an exact hit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

open Reestablish

structure Beside (h : Storage) (i j : ℕ) (x : ℝ) (v : Point) where
  a : Point
  b : Point
  left : Sample h i a
  right : Sample h j b
  interval : x∈Set.Ico a.1 b.1
  height : v=(x,edgeHeight a b x)

theorem adjacent_vertical (P Q : List Point) (a b : Point) (x : ℝ)
    (arr : ColumnArray (P++a::b::Q)) (hit : arr.Valid x) (br : x∈Set.Ico a.1 b.1) :
    arr.index x=P.length+1 ∧ arr.vertical x=(x,edgeHeight a b x) := by
  have left : P.length<(P++a::b::Q).length := by simp
  have right : P.length+1<(P++a::b::Q).length := by simp
  have l : (P++a::b::Q)[P.length]=a := by rw [List.getElem_append_right le_rfl];simp
  have r : (P++a::b::Q)[P.length+1]=b := by rw [List.getElem_append_right (by omega)];simp
  have low := (arr.before_after hit _ left).mp (by rw [l];exact br.1)
  have high : arr.index x≤P.length+1 :=
    le_of_not_gt fun h => br.2.not_ge (r ▸ (arr.before_after hit _ right).mpr h)
  have rank : arr.index x=P.length+1 := le_antisymm high low
  refine ⟨rank,?_⟩
  rw [ColumnArray.vertical,rank,ColumnArray.interpolate,dite_eq_left ⟨Nat.zero_lt_succ _,right.le⟩,dite_eq_left right]
  simp [l,r]

theorem Thread.beside {h L loc} (th : Thread h L loc) {a b x P Q}
    (arr : ColumnArray L) (shape : L=P++a::b::Q)
    (hit : arr.Valid x) (br : x∈Set.Ico a.1 b.1) :
    read h (loc a) 6=some (.ptr (loc b)) ∧ read h (loc b) 1=some (.ptr (loc a)) ∧
      arr.index x=P.length+1 ∧ Nonempty (Beside h (loc a) (loc b) x (arr.vertical x)) := by
  subst L
  obtain ⟨rank,eq⟩ := adjacent_vertical P Q a b x arr hit br
  have front := th.paths.forward
  have back := th.paths.backward
  rw [List.map_append,links_append] at front
  rw [List.map_append,List.map_cons,List.map_cons,List.reverse_append,List.reverse_cons,List.reverse_cons,
    List.append_assoc,List.append_assoc,links_append] at back
  exact ⟨front.2.1,back.2.1,rank,⟨⟨a,b,th.rows a (by simp),th.rows b (by simp),br,eq⟩⟩⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

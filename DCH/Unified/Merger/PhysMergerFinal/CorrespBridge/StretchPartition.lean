module
public import DCH.Unified.Merger.SpineBack.Locality
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack.Stretches
open Set DCH.Merger SpliceView

theorem append {T H E Z vs ws n m} (left : Stretches T H E Z vs n)
    (right : Stretches T H E Z ws m) : Stretches T H E Z (vs ++ ws) (n+m) := by
  induction left with
  | empty => simpa using right
  | edge _ ih => simpa only [List.cons_append,Nat.add_assoc] using edge ih
  | band zone range clip low high _ ih =>
    simpa only [List.append_assoc,Nat.add_assoc] using band zone range clip low high ih

private theorem edges {T H E Z} (vs : List Point) : Stretches T H E Z vs vs.length := by
  induction vs with
  | nil => exact empty
  | cons _ _ ih => simpa only [List.length_cons,Nat.add_comm] using edge ih

/-- Interior vertices lie strictly between two archive markers. -/
structure InteriorBand (T : Finset Point) (H : Finset Shortcut) (E : Finset Point) (Z : Set ℝ) where
  lo : Point
  hi : Point
  vertices : List Point
  left : lo ∈ E
  right : hi ∈ E
  zone : Ioo lo.1 hi.1 ⊆ Z
  range : ∀ v ∈ vertices, v.1 ∈ Ioo lo.1 hi.1
  clip : ∀ v ∈ vertices, v ∈ ClippedChain T H

/-- Each band may be preceded by edge contacts. A final edge run follows the last band. -/
theorem of_band_partition {T H E Z} (bands : List (List Point × InteriorBand T H E Z))
    (tail : List Point) :
    Stretches T H E Z (bands.flatMap (fun b => b.1 ++ b.2.vertices) ++ tail)
      ((bands.map (fun b => b.1.length)).sum + tail.length + bands.length +
        (bands.map (fun b => markerCount E b.2.lo.1 b.2.hi.1)).sum) := by
  induction bands with
  | nil => simpa using (edges (T:=T) (H:=H) (E:=E) (Z:=Z) tail)
  | cons b bs ih =>
    let a := b.2
    have run := band a.zone a.range a.clip ⟨a.lo,a.left,le_rfl⟩ ⟨a.hi,a.right,le_rfl⟩ ih
    have joined := (edges b.1).append run
    convert joined using 1
    · simp [a,List.append_assoc]
    · simp only [a,List.map_cons,List.sum_cons,List.length_cons]
      omega

end DCH.Unified.Merger.SpineBack.Stretches

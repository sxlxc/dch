module

public import DCH.Merger.SearchSpineMarkers
public import DCH.Merger.Machine.LostEqualityInterior
import Mathlib.Tactic

/-! An expanded margin only contributes an exterior marker to the
far right, or drops the unexpanded left marker at the far left.
Neither marker can be requested by an interior crossing. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

variable {part : ss.Local i j} {v : SpliceView} {l r' : Point}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {book : StationStore} {names : Stations.Names} {data : Stations.Exits}
  {d : Bool} {h : ℝ} {es : List (SiteEnd S T H)} {fuel : ℕ} {z : SiteEnd S T H}

open PointerMachine CertificateEventDelta
variable {ids : Markers} {pub : Point → EndRow} {pt : Point} {den : ℝ}

theorem columns_append (pub : Point → EndRow) (us vs : List End) :
    columnsOf pub (us++vs)=columnsOf pub us++columnsOf pub vs := by
  simp [columnsOf]

theorem skip_last (x : ℝ) (xs ys : List (ℕ × ℝ)) (none_ : firstAt x ys=none) :
    firstAt x (xs++ys)=firstAt x xs := by
  induction xs with
  | nil => exact none_
  | cons v tail ih =>
    obtain ⟨i,y⟩ := v
    simp only [List.cons_append,firstAt,ih]

theorem front_lookup (pub : Point → EndRow) (m : Margin i j)
    (es : List End) (x : ℝ) (lo : i.point.1<x) :
    firstAt x (columnsOf pub (j::es))=
    firstAt x (columnsOf pub ((m.sites table).records++es)) := by
  cases m with
  | same =>
    cases i with
    | selected => rfl
    | equality e =>
      change e.point.1<x at lo
      simp [columnsOf,ownerKey,crossingOf,firstAt,lo.ne',Margin.sites,Sites.records]
  | inverted => rfl

theorem back_lookup (pub : Point → EndRow) (m : Margin i j)
    (x : ℝ) (hi : x<j.point.1) :
    firstAt x (columnsOf pub (m.sites table).records)=none := by
  cases m with
  | same => rfl
  | inverted e f =>
    change x<f.point.1 at hi
    simp [columnsOf,ownerKey,crossingOf,firstAt,hi.ne,Margin.sites,Sites.records]

theorem inner_lookup (pub : Point → EndRow) {a' b' : SiteEnd S V H}
    {s : Sites table a' b'} (patch : ArchivePatch part s n)
    (m : pt∈interior patch.window.live) :
    firstAt pt.1 (columnsOf pub (i::part.live.records))=
      if pt∈patch.old.localPart.live.rightCrossings then some (pub pt).addr else none := by
  obtain ⟨lo,hi⟩ := interior_range m
  rw [patch.lowColumn] at lo
  rw [patch.highColumn] at hi
  rw [←first_crossing _ pub (right_eq (interior_right m))]
  change _=firstAt pt.1 (columnsOf pub patch.old.localPart.live.records)
  change _=firstAt pt.1 (columnsOf pub (((patch.old.left.sites table).append
    (part.live.append (patch.old.right.sites table))).records))
  rw [Sites.append_records,Sites.append_records,←List.append_assoc,columns_append,
    skip_last _ _ _ (back_lookup _ _ _ hi),front_lookup _ _ _ _ lo]

theorem Resident.interior_marker (live : Resident g ss rev)
    (fr : FringeInput part rev v l r' V) (shown : v.old∈upperVertices (S∪T : Finset Point))
    (labels : Labelled ss ids pub) {a' b' : SiteEnd S V H}
    {s : Sites table a' b'} (patch : ArchivePatch part s n)
    (m : pt∈interior patch.window.live) {num : ℝ} (pos : 0<den) (eq : num=pt.1*den) :
    let run := findMarker g ids num den (address w.point j) 27 (address w.point i)
    run.ret=some (if pt∈patch.old.localPart.live.rightCrossings then some (pub pt).addr else none) ∧
    run.time≤379 := by
  subst num
  have yes := live.markers fr shown labels pt.1 pos
  rw [←inner_lookup pub patch m]
  exact yes

end Spine
end DCH.Merger.ReversePatch

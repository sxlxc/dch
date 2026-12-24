module

public import DCH.Merger.SearchSpineDeltaTrim
import Mathlib.Tactic

/-! The old side of the finite event difference, with no access to either far boundary or the old site directory. -/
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


theorem trimmed (exp : Expanded part) (width : i.point.1<j.point.1)
    (reached : exp.Reached l r') (gap : exp.low.point.1<l.1 ∧ r'.1<exp.high.point.1)
    {first last : Bool}
    (a : first=decide (l.1 < i.point.1)) (z : last=decide (j.point.1<r'.1)) :
    exp.localPart.live.records.dropLast=
      (if first then [i] else [])++part.live.records.dropLast++(if last then [j] else []) := by
  have left := first_rows (table:=table) exp.left reached.1 gap.1 a
  have right := last_rows (table:=table) exp.right reached.2 gap.2 z
  have shape : exp.localPart.live.records=
      ((if first then [i] else [])++part.live.records.dropLast++(if last then [j] else []))++[exp.high] := by
    simp only [Expanded.localPart,Sites.append_records,left]
    conv_lhs => rw [right_end part.live width]
    simp only [List.append_assoc,right]
  rw [shape,List.dropLast_append_cons]
  simp

theorem compact_mapped (pub : Point → EndRow) (es : List End) :
    (es.map (cellMarker pub)).filterMap id=
      (es.filterMap (fun e => crossingOf (ownerKey e))).map (fun z => (pub z).addr) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | selected => exact ih
    | equality v => exact congrArg ((pub v.point).addr::·) ih

theorem Resident.retired (live : Resident g ss rev)
    (fr : FringeInput part rev v l r' V) (shown : v.old∈upperVertices (S∪T : Finset Point))
    (labels : Labelled ss ids pub) (exp : Expanded part)
    (reached : exp.Reached l r') (gap : exp.low.point.1<l.1 ∧ r'.1<exp.high.point.1) :
    let call := Spine.retired g ids (address w.point i) (address w.point j)
      (inward v false i.point) (inward v true j.point)
    call.ret=(interior exp.localPart.live).map (fun q => (pub q).addr) ∧ call.time≤534 := by
  have wide := part.before.order.trans_lt (fr.width.trans_le part.after.order)
  have diff : u≠w := fun eq => wide.ne (congrArg (fun e : End => e.point.1) eq)
  have bound := part.station_bound fr.edit fr.left fr.right fr.first fr.last fr.cuts
    fr.oldGP fr.oldDis fr.separate
  have value := read_interval (fuel:=27) part.live (live.adjacent fr shown) (LocalLabels part labels)
    (fun _ m => live.probe diff ((ss.index _).mp (Stations.interval_member part m))) (by omega)
  have time := interval_cost g ids (address w.point j) (address w.point i) 27
  have a : inward v false i.point=decide (l.1 < i.point.1) := by rw [inward,fr.left];rfl
  have z : inward v true j.point=decide (j.point.1<r'.1) := by rw [inward,fr.right];rfl
  simp only [Spine.retired,TimeM.time_bind,TimeM.time_tick,TimeM.ret_bind,value,compact_cost]
  constructor
  · unfold EqualityIndex.interior
    rw [trimmed exp fr.width reached gap a z,←compact_mapped]
    conv_lhs => rw [right_end part.live fr.width]
    cases inward v false i.point <;> cases inward v true j.point <;>
      simp only [↓reduceIte,Bool.false_eq_true,List.map_append,List.map_cons,List.map_nil,
        List.nil_append,←List.cons_append,compact_last] <;>
      first | rfl | exact compact_last _ _ _
  · split <;> simp only [List.length_tail,List.length_map,List.length_cons] <;> omega

end Spine
end DCH.Merger.ReversePatch

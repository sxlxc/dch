module

public import DCH.Merger.SearchSpineStops
public import DCH.Merger.ReestablishPatchCrossings
import Mathlib.Tactic

/-! Restricting a station list to a closed interval of the new
tape retains both endpoints, including an endpoint also shared with
the old exterior. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open Links
variable {g : Store} {d e m : Point} {ps qs : List Point}


variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

theorem Line.stop_slice (front : Line a d xs) (mid : Line d e ys) (back : Line e b zs)
    (mem : c∈stops a (xs++(ys++zs))) (range : c.1∈Icc d.1 e.1) :
    c∈stops d ys := by
  simp only [stops,List.map_append,List.mem_cons,List.mem_append] at mem
  rcases mem with eq|first|second|last
  · have eq' := front.final_stop (d:=c) (List.mem_cons.mpr (.inl eq)) range.1
    rw [eq']
    exact .head _
  · have eq' := front.final_stop (d:=c) (.tail _ first) range.1
    rw [eq']
    exact .head _
  · exact .tail _ second
  · have eq' := back.first_stop (d:=c) (.tail _ last) range.2
    rw [eq']
    exact mid.last_stop

theorem Cover.stops (cv : Cover ss rev xs) (mem : c∈crossingPoints ss) :
    c∈Spine.stops u.point xs := by
  obtain ⟨i,m,h⟩ := List.mem_filterMap.mp mem
  have col : i.point=c := by
    cases i with
    | selected => simp [ownerKey,crossingOf] at h
    | equality e => simpa [ownerKey,crossingOf,SiteEnd.point] using h
  rcases (incident (ss:=ss) (marks ss rev) m).2 with front|⟨x,hx,point,_⟩
  · rw [front,col]
    exact .head _
  · exact .tail _ (List.mem_map.mpr ⟨x,cv.2.mem_iff.mpr hx,point.trans col⟩)

theorem local_crossing {i j : SiteEnd S T H} (part : ss.Local i j)
    (mem : c∈part.live.rightCrossings) : c∈crossingPoints ss := by
  obtain ⟨z,m,key⟩ := List.mem_filterMap.mp mem
  refine List.mem_filterMap.mpr ⟨z,.tail _ ?_,key⟩
  rw [congrArg Sites.records part.same,Sites.append_records,Sites.append_records]
  exact List.mem_append_right _ (List.mem_append_left _ m)

end Spine
end DCH.Merger.ReversePatch

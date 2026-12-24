module

public import DCH.Merger.SearchSpineIncidenceEnds
public import DCH.Merger.ExchangeReady
import Mathlib.Tactic

/-! Both directions of the interleaved tape emit exactly the writes
of the paper's lost-equality index. No exterior station is read. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open ReverseWing Links
variable {α β : EdgeEquality T S K} {e f : EdgeEquality S T H} {g : Store}
  {i j : SiteEnd S T H}

open Physical.PaperReplace.EqualityIndex LostEquality
variable {face other : EndRow}

variable {fields : Ref → EndRow} {ptr : Ref} {right : Bool} {terminal : Point}
local notation "hits_" => LostEquality.Entry Links.Ref

theorem streak_hits (line : Line a b xs) (valid : Valid g xs)
    (geo : Exchange.Geometry S T H K) (low : α.point=e.point) (high : β.point=f.point)
    (wide : e.point.1<f.point.1) (neg : Ioo e.point.1 f.point.1 ⊆ reverseZone S T H)
    (s : HeldSites tab (.equality α) (.equality β)) (sub : (tokens s).map ready⊆xs)
    (faces : ∀z : EdgeEquality S T H,Facing z (indexedFaces fields b z)) :
    ((tokens s).map ready).flatMap (hits g fields)=
      (boundary (indexedFaces fields b) e f).map (pointRef b) := by
  obtain ⟨l,r⟩ := limits line valid geo low high wide neg s sub
  have width : (SiteEnd.equality α).point.1<(SiteEnd.equality β).point.1 := by
    change α.point.1<β.point.1
    rwa [low,high]
  rw [interval_hits line valid s sub width
    (fun z pos => (interior_selected (p:=z) geo low high neg pos).1)]
  simp only [endHits,signal,↓reduceIte,SiteEnd.point,low,high,boundary,List.map_append,
    left_hit (faces e) l,right_hit (faces f) r]

theorem held_hits (line : Line a b xs) (valid : Valid g xs)
    (geo : Exchange.Geometry S T H K)
    (faces : ∀z : EdgeEquality S T H,Facing z (indexedFaces fields b z))
    (s : Sites table i j) (other : Opposite (K:=K) tab s.bands)
    (sub : held other⊆xs) :
    (held other).flatMap (hits g fields)=
      (LostEquality.rows (indexedFaces fields b) s).map (pointRef b) := by
  induction s with
  | done => cases other; rfl
  | @step p q r cell tail ih =>
    cases cell with
    | forward =>
      cases other with
      | forward _ _ rest => exact ih rest sub
    | reverse e f wide neg =>
      cases other with
      | reverse _ _ l h low high s rest =>
        have eq : held (Opposite.reverse _ _ l h low high s rest)=
            (tokens s).map ready++held rest := by
          simp only [held,Opposite.blocks,flat_cons,List.map_append]
        erw [eq] at sub ⊢
        rw [List.flatMap_append,LostEquality.rows,List.map_append,
          streak_hits line valid geo low high wide (fun _ m => neg _ m) s
            (fun _ m => sub (List.mem_append_left _ m)) faces,
          ih rest (fun _ m => sub (List.mem_append_right _ m))]

def FaceIndex (fields : Ref → EndRow) (b : Point) (S T : Finset Point) (H : Finset Shortcut) :=
  ∀z : EdgeEquality S T H,Facing z (indexedFaces fields b z)

theorem Resident.entries (live : Resident g ss rev)
    (geo : Exchange.Geometry S T H K) (faces : FaceIndex fields w.point S T H) :
    (readHits g fields (held rev)).ret=
      (LostEquality.rows (indexedFaces fields w.point) ss).map (pointRef w.point) := by
  obtain ⟨xs,cv,valid⟩ := live
  rw [(read_hits ..).1]
  exact held_hits cv.1 valid geo faces ss rev fun _ m =>
    cv.2.mem_iff.mpr (List.mem_append_right _ m)

theorem Resident.opposite_entries (live : Resident g ss rev)
    {next : Sites tab p q} {back : Opposite (K:=H) table next.bands}
    (turn : Exchange.Reoriented ss rev next back)
    (faces : FaceIndex fields q.point T S K) :
    (readHits g fields ss.slots).ret=
      (LostEquality.rows (indexedFaces fields q.point) next).map (pointRef q.point) := by
  rw [←(swapped turn.toSwapped).2]
  exact (live.turn turn.toSwapped).entries turn.valid.geometry faces

end Spine
end DCH.Merger.ReversePatch

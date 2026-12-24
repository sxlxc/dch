module

public import DCH.Merger.SearchSpineLostRefresh
public import DCH.Merger.SearchSpineDistribute
import Mathlib.Tactic

/-! Both underlying facing edges can be stored at each public
crossing, independently of which input is currently being edited. -/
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

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {faces : EdgeFields}

def OnEdge (T : Finset Point) (q : Point) (face : EndRow) :=
  ∃l r,face.pair=some (l,r) ∧ DCH.Adjacent (upperVertices T) l r ∧ q.1∈Ioo l.1 r.1

def BothEdges (S T : Finset Point) (b : Point) (points : List Point) (faces : EdgeFields) :=
  ∀c∈points, OnEdge T c (faces.moving (atGuard b c)) ∧ OnEdge S c (faces.fixed (atGuard b c))

theorem OnEdge.facing {face : EndRow} (ok : OnEdge T e.point face) :
    LostEquality.Facing e face.pair := by
  obtain ⟨l,r,eq,adj,span⟩ := ok
  rw [eq]
  exact ⟨adj,span⟩

theorem crossed (ready : Exchange.Ready ss rev)
    (range : c.1∈Icc u.point.1 w.point.1) (both : c∈upperHull S ∧ c∈upperHull T) :
    c∈crossingPoints ss := by
  obtain ⟨e,f,l,r,rfl,rfl,strip,_⟩ := ready.boundaries
  obtain ⟨z,m,id⟩ := Finset.mem_image.mp
    ((ss.front_index strip.forward strip.width strip.gp strip.dis strip.front strip.domains range).mpr both)
  have found : SiteEnd.equality z∈SiteEnd.equality e::ss.records :=
    (ss.index _).mp (by simp [ends,m])
  exact List.mem_filterMap.mpr ⟨_,found,by rw [←id]; rfl⟩

theorem crossed_first (ready : Exchange.Ready ss rev) (e : EdgeEquality S T H) :
    e.point∈crossingPoints ss :=
  crossed ready (ready.covers e) ⟨e.front,(front_unchanged ready.geometry.front e.inner).mp e.facing⟩

theorem crossed_second (ready : Exchange.Ready ss rev) (e : EdgeEquality T S K) :
    e.point∈crossingPoints ss := by
  obtain ⟨_,_,_,_,_,_,_,_,all_⟩ := ready.boundaries
  exact crossed ready (all_ e) ⟨(front_unchanged ready.geometry.back e.inner).mp e.facing,e.front⟩

theorem crossing_point {c : Point} (mem : c∈crossingPoints ss) :
    ∃e : EdgeEquality S T H,e.point=c := by
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp mem
  cases i with
  | selected => simp [ownerKey,crossingOf] at hit
  | equality e => exact ⟨e,by simpa [ownerKey,crossingOf] using hit⟩

theorem BothEdges.faces_ (valid : BothEdges S T w.point (crossingPoints ss) faces)
    (ready : Exchange.Ready ss rev) : Faces ss rev faces :=
  ⟨fun e => (valid _ (crossed_first ready e)).1.facing,
    fun e => (valid _ (crossed_second ready e)).2.facing⟩

theorem BothEdges.flip (valid : BothEdges S T w.point (crossingPoints ss) faces)
    (ready : Exchange.Ready ss rev)
    {next : Sites tab p q} {inv : Opposite (K:=H) table next.bands}
    (turn : Exchange.Reoriented ss rev next inv) :
    BothEdges T S q.point (crossingPoints next) faces.turn := by
  rw [turn.high]
  intro c m
  obtain ⟨e,rfl⟩ := crossing_point m
  exact (valid _ (crossed_second ready e)).symm

end Spine
end DCH.Merger.ReversePatch

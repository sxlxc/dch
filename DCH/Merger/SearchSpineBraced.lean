module

public import DCH.Merger.SearchSpineCache
public import DCH.Merger.ExchangeAnchors
import Mathlib.Tactic

/-! Uniqueness of the two lost-equality tables needs only the proper end crossings. In particular it holds between repair and the creation of the new shortcuts. -/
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


theorem BothEdges.at_margins (ok : BothEdges S T w.point (crossingPoints ss) faces)
    (bound : Exchange.Braced u w K) (live : Resident g ss rev) :
    Unique ((held rev).flatMap (hits g faces.moving)) ∧
    Unique (ss.slots.flatMap (hits g faces.fixed)) := by
  obtain ⟨e,f,x,y,rfl,rfl,strip,forward,back⟩ := bound
  have crossed (z : Point) (pos : z.1∈Icc e.point.1 f.point.1)
      (both : z∈upperHull S ∧ z∈upperHull T) : z∈crossingPoints ss := by
    obtain ⟨v,m,id⟩ := Finset.mem_image.mp
      ((ss.front_index strip.forward strip.width strip.gp strip.dis strip.front strip.domains pos).mpr both)
    have found : SiteEnd.equality v∈SiteEnd.equality e::ss.records :=
      (ss.index _).mp (by simp [ends,m])
    exact List.mem_filterMap.mpr ⟨_,found,by rw [←id];rfl⟩
  obtain ⟨other,inverse,sw⟩ := Exchange.turn strip.toGeometry ss rev strip.lo strip.hi
  refine ⟨registered_once live strip.toGeometry ?_,?_⟩
  · intro i
    have m := crossed i.point (forward i) ⟨i.front,(front_unchanged strip.front i.inner).mp i.facing⟩
    exact (ok _ m).1.facing
  · rw [←(swapped sw).2]
    apply registered_once (live.turn sw) strip.flip.toGeometry
    intro i
    have m := crossed i.point (back i) ⟨(front_unchanged strip.back i.inner).mp i.facing,i.front⟩
    change LostEquality.Facing i (faces.fixed (atGuard y.point i.point)).pair
    rw [strip.hi]
    exact (ok _ m).2.facing

end Spine
end DCH.Merger.ReversePatch

module

public import DCH.Merger.RimEnds
import Mathlib.Tactic

/-! Recognize the common boundary columns as the finite gate set.
For nested extremes, every such column carries a proper crossing in
both orientations. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex Seeding Exchange
open scoped Classical

namespace Rim
variable {S T : Finset Point} {l r p q x y : Point} {t : ℝ}

def columns (S T : Finset Point) := ((gateList S T).map fun g => g.point.1).toFinset

theorem column_iff : t∈columns S T ↔ present (gateList S T) t := by
  rw [columns,List.mem_toFinset,List.mem_map]
  rfl

theorem span {L : List Point} (m : InnerSpan L t) : Spans L t := by
  obtain ⟨⟨a,ha,la⟩,b,hb,lb⟩ := m
  exact ⟨⟨a,ha,la.le⟩,b,hb,lb.le⟩

theorem meet (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (a : q∈upperHull S) (b : q∈upperHull T)
    (left : InnerSpan (UpperChain S) q.1) (right : InnerSpan (UpperChain T) q.1) :
    q.1∈columns S T :=
  column_iff.mpr (meeting_gate gp dis (span left) (span right)
    ((at_roof a left).symm.trans (at_roof b right)))

theorem hit (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (m : t∈columns S T) : ∃e : EdgeEquality S T ∅,e.point.1=t := by
  obtain ⟨g,mg,col⟩ := column_iff.mp m
  obtain ⟨e,eq⟩ := (gate_valid gp dis mg).1
  exact ⟨e,(congrArg Prod.fst eq).trans col⟩

theorem facing (e : EdgeEquality S T ∅) : e.point∈upperHull T := by
  simpa only [clipped_empty_eq,upperHull] using e.facing

theorem Nested.column (h : Nested S T l r) (gp : GeneralPosition (S∪T : Finset Point))
    (dis : Disjoint S T) (a : q∈upperHull S) (b : q∈upperHull T) : q.1∈columns S T :=
  let i := h.common a b
  meet gp dis a b i.1 i.2

theorem Nested.dual (h : Nested S T l r) (gp : GeneralPosition (S∪T : Finset Point))
    (dis : Disjoint S T) (e : EdgeEquality S T ∅) : ∃f : EdgeEquality T S ∅,f.point=e.point := by
  obtain ⟨a,b⟩ := h.common e.front (facing e)
  have swap : GeneralPosition (T∪S : Finset Point) := by rwa [Finset.union_comm]
  obtain ⟨f,eq⟩ := hit swap dis.symm (meet swap dis.symm (facing e) e.front b a)
  exact ⟨f,Prod.ext eq (f.height.trans (by rw [eq,←at_roof (facing e) b]))⟩

end Rim

end DCH.Merger

module
public import DCH.Unified.Merger.TwoPhaseEngine.CellLedger
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open DCH.Merger OracleArray Overlay Set
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
local notation "End" => SiteEnd S T H
local notation "Cert" => PointCertificate S T H
local notation "Ev" => PhaseEvent S T H


open DCH.Merger.Physical BridgeCode
namespace CellTrace

/-- One positive-width old interval together with its actual repair. -/
structure Repair (S T : Finset Point) where
  U : Finset Point
  H : Finset Shortcut
  W : EdgeWindows S U
  p : SiteEnd S T H
  q : SiteEnd S T H
  s : PayloadState S
  F : List (StoredBand S T H)
  events : List (PhaseEvent S T H)
  run : CellTrace W p q s F events
  model : RoofSite S T U H p.point.1 q.point.1
  width : p.point.1 < q.point.1
  cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)

def Repair.ends (a : Repair S T) (z : Point) := z.1 = a.p.point.1 ∨ z.1 = a.q.point.1

def rebuilt (rs : List (Repair S T)) := rs.toFinset.biUnion (fun a => storedOrigins a.F)

theorem retain_all {rs : List (Repair S T)} {z : Point} (vertex : z ∈ upperVertices S)
    (inside : z ∈ interior (upperClosure T)) (edge : ∃ a ∈ rs, a.ends z) :
    z ∈ rebuilt rs := by
  obtain ⟨a,m,endpt⟩ := edge
  exact Finset.mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr m,
    a.run.retains a.model a.width a.cuts vertex inside endpt⟩

variable {I J : Inputs} {old new outside : Finset Point}

/-- Selections in the unchanged exterior are copied. Within the repair,
only old boundary locations are needed, even if adjacent cells change. -/
theorem preserves
    (rs : ∀ b, List (Repair (J.side b).toFinset (J.side (!b)).toFinset))
    (cover : ∀ b z, z ∈ I.side b → z ∈ J.side b → z ∈ old → z ∉ outside →
      z ∈ upperVertices (J.side b).toFinset ∧ ∃ a ∈ rs b, a.ends z)
    (write : outside ∪ (rebuilt (rs false) ∪ rebuilt (rs true)) ⊆ new) :
    PreservesSelections I J old new := by
  intro b z before after selected inside
  apply write
  by_cases ext : z ∈ outside
  · exact Finset.mem_union_left _ ext
  obtain ⟨vertex,edge⟩ := cover b z before after selected ext
  have keep := retain_all vertex inside edge
  apply Finset.mem_union_right
  cases b
  · exact Finset.mem_union_left _ keep
  exact Finset.mem_union_right _ keep

end CellTrace

end DCH.Unified.Merger.TwoPhaseEngine

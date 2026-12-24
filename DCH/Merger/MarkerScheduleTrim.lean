module

public import DCH.Merger.CreateCursorRun
import Mathlib.Tactic

/-! Narrow a marker schedule at two columns that do not split any ordinary certificate gap. A reverse streak may cross either boundary. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open Cslib.Algorithms.Lean CreateShortcuts
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

namespace MarkerSchedule

def trimMarks (u v : ℝ) (E : Finset Point) := E.filter (fun p => p.1∈Icc u v)

def trimGaps (u v : ℝ) (gs : List Gap) :=
  gs.filter (fun m => decide (m.lo.1∈Icc u v ∧ m.hi.1∈Icc u v))

structure Trim (a b u v : ℝ) (gs : List Gap) : Prop where
  left : a≤u
  mid : u≤v
  right : v≤b
  first : ∀m∈gs,u∉m.slab
  last : ∀m∈gs,v∉m.slab

variable {u v : ℝ}

theorem Trim.schedule (t : Trim a b u v gs) (plan : MarkerSchedule Z a b E gs) :
    MarkerSchedule Z u v (trimMarks u v E) (trimGaps u v gs) := by
  have old (m) (mm : m∈trimGaps u v gs) := (List.mem_filter.mp mm).1
  refine ⟨t.mid,fun _ m => (Finset.mem_filter.mp m).2,fun m mm => plan.width _ (old m mm),?_,
    plan.sorted.filter _,fun m mm _ e => plan.clear _ (old _ mm) _ (Finset.mem_filter.mp e).1,?_⟩
  · intro m mm
    obtain ⟨l,r⟩ := of_decide_eq_true (List.mem_filter.mp mm).2
    have ends := plan.ends _ (old m mm)
    exact ⟨Finset.mem_filter.mpr ⟨ends.1,l⟩,Finset.mem_filter.mpr ⟨ends.2,r⟩⟩
  · intro x hx z
    rcases plan.covers x (Ioo_subset_Ioo t.left t.right hx) z with ⟨p,hp,col⟩|⟨m,mm,l,r⟩
    · exact .inl ⟨p,Finset.mem_filter.mpr ⟨hp,col.symm ▸ Ioo_subset_Icc_self hx⟩,col⟩
    have lo := le_of_not_gt (fun h => t.first m mm ⟨h,hx.1.trans r⟩)
    have hi := le_of_not_gt (fun h => t.last m mm ⟨l.trans hx.2,h⟩)
    exact .inr ⟨m,List.mem_filter.mpr ⟨mm,decide_eq_true
      ⟨⟨lo,(l.trans hx.2).le⟩,⟨(hx.1.trans r).le,hi⟩⟩⟩,l,r⟩

end MarkerSchedule

end DCH.Merger

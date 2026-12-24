module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontVisible
public import DCH.Unified.Merger.TwoPhaseEngine.LiveJobs
public import DCH.Unified.Merger.TwoPhaseEngine.FrontPath
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Name)
open PerturbCmp Overlay Filter CutList ColumnRay DisjointCoreTwoPhase
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

include post

open CertRefine Fusion Refine MergerBands MergerCharges ArchiveWindow Second



/-- The two endpoints of every inspected original edge are addressable,
even if only a proper subsegment occurs on the clipped roof. -/
theorem front_contact_input (legal : J.Legal) (ends : ClearEnds data b) :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side (!b)).toFinset
      let T := ((painted τ J G).side b).toFinset
      let H := x.family τ b
      ∃ loc, Contact.AccessPath data b ext τ T H loc ∧ Contact.Input data (!b) ext τ S T H loc ∧
        ∀ lo hi, RoofSite S T (discretize T H) H lo hi →
        ∀ e : EdgeEquality S T H, e.point.1 ∈ Set.Icc lo hi →
          Contact.CrossingData data b τ T H e.point loc := by
  filter_upwards [front_contacts post legal ends,front_visible post legal] with τ info vis
  obtain ⟨loc,path,_,input⟩ := info
  exact ⟨loc,path,input,vis loc path⟩

end DCH.Unified.Merger.TwoPhaseEngine

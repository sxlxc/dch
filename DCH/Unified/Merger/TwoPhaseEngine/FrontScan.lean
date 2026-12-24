module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontCover
public import DCH.Unified.Merger.TwoPhaseEngine.ScanAvailable
public import DCH.Unified.Merger.TwoPhaseEngine.LiveSplit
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

theorem front_scan_data (legal : J.Legal) (ends : ClearEnds data b) :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side (!b)).toFinset
      let T := ((painted τ J G).side b).toFinset
      let H := x.family τ b
      ∃ loc, Contact.AccessPath data b ext τ T H loc ∧
        ScanData data (!b) τ ext S T H loc := by
  filter_upwards [front_contacts post legal ends,front_access post legal,post.model.exact,
    Contact.guards post.pins b,Wing.clipped_signs ext data b] with τ info access now gds sg
  obtain ⟨loc,path,cuts,input⟩ := info
  have valid : ∀ k ∈ data.cuts b, (k.left.eval τ).1 < (k.right.eval τ).1 := by
    intro k mk
    obtain ⟨_,_,br,_,_⟩ := gds k mk
    obtain ⟨w,mw,own⟩ := br.nonempty
    obtain ⟨_,ev,_⟩ := ((now b).2.2 w mw k mk).mp own
    unfold SymbolicCreate.SymShortcut.evalOption at ev
    split at ev
    · assumption
    · contradiction
  have surf : Wing.ClippedSurface data b ext τ ((painted τ J G).side b).toFinset (x.family τ b) :=
    ⟨access b,(now b).2.2,(now b).1.region,valid,gds.clear ends,post.pins⟩
  exact ⟨loc,path,⟨input,post.lanes,cuts,by rw [Bool.not_not];exact surf,by rw [Bool.not_not];exact sg⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine

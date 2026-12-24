module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamEntry
import Mathlib.Tactic

/-! Lower a selected-end adjustment to the same finite scan that consumes the archived source thread and the current clipped chain. The work is a constant multiple of the historical adjustment charge. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}
open Shadow EqualityIndex
variable {adj : Option Point} {right : Bool}
variable {X : Finset Point} {row : SiteInput X} {node i j : ℕ}
variable {L : List Point} {loc : Point→ℕ} {idx : ℕ} {cur : EdgeCursor L} {h : Storage}
variable {dir : Bool}
open Historical
variable {T : Finset Point} {G : Finset Shortcut} {lo hi : ℝ} {next : Word}
local notation "roof_" => UpperChain (discretize T G)
local notation "ray_" => PointCertificate X T G
variable {cert : PointCertificate X T G} {array : AlignedArray (UpperChain (discretize T G)) lo hi}

theorem canonical (eq : cert.origin=row.p) : CandidateWindow.view row=CandidateWindow.view (rayRow cert) := by
  obtain ⟨r,l⟩ := row.ray.directions_congr cert.rays eq.symm
  simp only [CandidateWindow.view,rayRow,l,r,eq]

theorem exact_contact (model : RoofSite X T (discretize T G) G lo hi) (cert : ray_) (dir : Bool) :
    Single roof_ ((rayRow cert).probe dir) (SiteInput.exitPoint cert dir) := by
  obtain ⟨_,_,only_⟩ := (rayRow cert).probe_exit cert rfl dir
  intro p on_ out
  apply only_ p on_
  rw [←model.clipped]
  exact (upperHull_iff_graph_or_ray p).mpr (.inl out)

theorem selected_runs (input : Input s node)
    (th : Thread s.heap roof_ loc) (model : RoofSite X T (discretize T G) G lo hi)
    (stored : Direct.Junction.decode s.heap node=some (CandidateWindow.view row)) (eq : cert.origin=row.p)
    (at_ : cert.origin.1=column lo hi dir) (inside : (SiteInput.exitPoint cert dir).1∈Icc lo hi)
    (cursor : AtRank roof_ loc (array.store.index (column lo hi dir)) (s.reg 145) next) :
    let shot := shootArray ((rayRow cert).probe dir) (array.cursor (!dir))
    ∃t work,(castRay dir).Runs s t work s.size ∧ Frame s t ∧
      Answer t loc shot.rest (SiteInput.exitPoint cert dir) ∧
      Adjust array dir (.selected cert) (7+shot.tests) ∧
      work≤900*(7+shot.tests) ∧ work≤900*(closedColumns roof_ lo hi+4) := by
  have position : column lo hi dir∈Icc lo hi := by
    cases dir
    · exact ⟨array.width,le_rfl⟩
    · exact ⟨le_rfl,array.width⟩
  obtain ⟨found,bill⟩ := Historical.read_ray model array cert dir inside
  rw [canonical eq] at stored
  obtain ⟨t,run,kept,ans⟩ := cast_runs input th (upperChain_increasing _) stored at_
    (model.outerSpan _ position) cursor found (exact_contact model cert dir)
  exact ⟨t,_,run,kept,ans,.selected cert found,by omega,by omega⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

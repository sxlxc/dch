module
public import DCH.Unified.Merger.TwoPhaseEngine.ActiveCut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open ColumnRay CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan
namespace Wing

open FingerTree24Mut
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h g : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {cur : Word} {s : State}

variable {k : Cut} {tip : Loc} {i : ℕ} {vs : List Loc}

structure ActiveRay (τ : Params) (k : Cut) (c : PointCertificate S T G)
    (j : ColumnRay.Shot) (back : Bool) : Prop where
  lt : (k.left.eval τ).1 < (k.right.eval τ).1
  mem : (⟨k.left.eval τ,k.right.eval τ,lt⟩ : Shortcut) ∈ G
  loc : c.origin.1 ∈ Set.Icc (k.left.eval τ).1 (k.right.eval τ).1
  hit : Scan.side j.line (outerTip back k) = false → ActiveAt τ T G k j.line

theorem CutSurface.active (face : CutSurface τ k c) : ActiveRay τ k c j back := by
  refine ⟨face.lt,face.mem,face.loc,fun _ w mw _ => ?_⟩
  exact convex_clippedRegion (convex_upperClosure T) G face.l face.r
    (sub_nonneg.mpr mw.2) mw.1 (by ring : 1-w+w=1)

theorem CutRay.active_route (ray : CutRay x sd τ f c j back k i tip vs)
    (face : ActiveRay τ k c j back) :
    ∃ out, Route x sd τ f c j back (.ptr i) vs (Billed x sd τ c j back k vs) out ∧
      (Scan.side j.line (outerTip back k) = false → out = hitLine j.line k) := by
  unfold Billed
  cases hit : Scan.side j.line (outerTip back k)
  · have contact := cut_contact ray.setup ray.signs.1 ray.signs.2 face.lt face.mem
      face.loc hit (face.hit hit)
    exact ⟨_,ray.toCovered.lands ray.path hit (.inr contact),fun _ => rfl⟩
  obtain ⟨out,ext⟩ := ray.outside hit
  exact ⟨_,ray.toCovered.miss hit ext,by simp⟩


end Wing
end DCH.Unified.Merger.TwoPhaseEngine

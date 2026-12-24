module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceFills
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}


open Set Historical Overlay GuardIndex PhysMergerStep
namespace Western
variable {S V T : Finset Point} {H L : Finset Shortcut} {view : SpliceView}
  {l y : Point} {tab : CandidateTable V} {source : CandidateTable S}
  {i j left right : SiteEnd S V H} {all : Sites source left right} {part : all.Local i j}
  {back : Opposite (K:=L) tab all.bands} {store : CandidateTable T}
  {bs : List (SiteBand S T H)}

theorem first_false {l h t : ℝ} (op : Opposite (K:=L) store bs)
    (tile : SiteBand.Tiling (discretize T H) l h bs)
    (lo : l < t) (hi : t ≤ h)
    (outside : ∀ x ∈ Ioo l t, roof (UpperChain S) x ≤ roof (UpperChain (discretize T H)) x) :
    (TwoPhaseEngine.order op).head? = some false := by
  cases op with
  | done => cases tile; exact (lo.not_ge hi).elim
  | forward => rfl
  | reverse e f _ _ _ _ _ _ =>
    cases tile with
    | cons _ sound width tail =>
      obtain ⟨x,xl,xr⟩ := exists_between (lt_min lo width)
      exact ((sound.2.2 x ⟨xl,(lt_min_iff.mp xr).2⟩).not_ge
        (outside x ⟨xl,(lt_min_iff.mp xr).1⟩)).elim

theorem outward (fr : FringeInput part back view l y T) (west : i.point.1 ≤ l.1)
    (east : y.1 ≤ j.point.1) (op : Opposite (K:=L) store (ArchiveWindow.interiorBands bs))
    (clean : SiteBand.Fused (discretize T H) i.point.1 j.point.1 (SiteBand.fuse bs)) :
    (TwoPhaseEngine.order op).head? = some false := by
  have ends : ArchiveWindow.interiorBands bs = SiteBand.fuse bs := by
    apply clean.closed_ends
    exact ⟨(site_height i).symm.le.trans (closure_iff_roof.mp
      (wing_zero fr.edit fr.left fr.right i (.inl west)).1).2,
      (site_height j).symm.le.trans (closure_iff_roof.mp
      (wing_zero fr.edit fr.left fr.right j (.inr east)).1).2⟩
  have dist := guard_distinct i l (fr.edit.old_left_link fr.left).1
    (span_before fr.shrink (fr.domain _ ⟨le_rfl,fr.width.le⟩).2) fr.oldGP fr.oldDis fr.cuts
  have lt := lt_of_le_of_ne west dist
  have lq := (fr.edit.old_left_link fr.left).2.2.1.trans
    ((fr.edit.old_right_link fr.right).2.2.1.trans_le east)
  refine first_false (t:=l.1) (l:=i.point.1) (h:=j.point.1) op
    (by rw [ends];exact clean.tiling) lt lq.le ?_
  intro x cross
  have sign := Sites.choice_wings part fr.left fr.right fr.first fr.last x
    ⟨cross.1,cross.2.trans lq⟩ (.inl ⟨_,fr.left,cross.2⟩)
  obtain ⟨v,mv,le⟩ := (closure_iff_roof.mp (endpoint_mem i)).1.1
  obtain ⟨w,mw,ge⟩ := (closure_iff_roof.mp (endpoint_mem j)).1.2
  have prev : (x,roof (UpperChain S) x) ∈ upperClosure (discretize V H) :=
    closure_iff_roof.mpr ⟨⟨⟨_,mv,le.trans cross.1.le⟩,_,mw,(cross.2.trans lq).le.trans ge⟩,sign⟩
  rw [discretize_exact] at prev
  have now := (fr.edit.guard_fiber fr.left fr.right (.inl cross.2.le)).mp prev
  rw [←discretize_exact] at now
  exact (closure_iff_roof.mp now).2

end Western
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish

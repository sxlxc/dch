module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateWindowAgree
public import DCH.Merger.SpliceExtremeLocality
import Mathlib.Tactic

/-! The cut incidences at a column determine the entire clipped fibre, its strict vertices and its boundary contacts. Other cuts are inactive on an open neighborhood. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts
open Filter
open scoped Topology
open ShortcutGuardScan (Ordered Increasing)
variable {l mid r : List CutGuard} {ms : List Point} {blocks : List Block}

variable {K N : Finset Shortcut} {x : ℝ} {old next : List CutGuard} {g : CutGuard}

private def common (T : Finset Point) (H K : Finset Shortcut) :=
  ⋂ k∈H \ K,{p : Point | p.1∉k.extent (upperClosure T)}

private theorem common_open (T : Finset Point) (H K : Finset Shortcut) : IsOpen (common T H K) := by
  apply isOpen_biInter_finset
  intro k _
  have closed : IsClosed (k.extent (upperClosure T)) :=
    (isClosed_upperClosure T).preimage (continuous_id.prodMk k.continuous_height)
  exact (closed.preimage continuous_fst).isOpen_compl

private theorem common_restrict {p} (m : p∈common T H K) (u : p∈clippedRegion (upperClosure T) K) :
    p∈clippedRegion (upperClosure T) H := by
  obtain ⟨mem,stored⟩ := mem_clippedRegion.mp u
  refine mem_clippedRegion.mpr ⟨mem,fun k mk => ?_⟩
  by_cases hm : k∈K
  · exact stored k hm
  obtain ⟨y,le,yes⟩ := mem
  exact le_of_not_gt (fun gt => mem_iInter₂.mp m k (Finset.mem_sdiff.mpr ⟨mk,hm⟩) ⟨y,gt.le.trans le,yes⟩)

theorem Agrees.of_hits (same : ∀k,x∈k.extent (upperClosure T) → (k∈H ↔ k∈K)) : Agrees T H K x := by
  let U := common T H K ∩ common T K H
  let A := clippedRegion (upperClosure T) H
  let B := clippedRegion (upperClosure T) K
  have op : IsOpen U := (common_open ..).inter (common_open ..)
  have at_ (p : Point) (col : p.1=x) : p∈U := by
    subst x
    exact ⟨mem_iInter₂.mpr fun k m hit =>
      (Finset.mem_sdiff.mp m).2 ((same k hit).mp (Finset.mem_sdiff.mp m).1),
      mem_iInter₂.mpr fun k m hit =>
        (Finset.mem_sdiff.mp m).2 ((same k hit).mpr (Finset.mem_sdiff.mp m).1)⟩
  have agree (p) (m : p∈U) : p∈A ↔ p∈B := ⟨common_restrict m.2,common_restrict m.1⟩
  refine ⟨same,fun p col => ?_,fun p col => ?_⟩
  · exact ⟨SpliceView.convex_local_extreme (convex_clippedRegion (convex_upperClosure T) K)
        op (at_ p col) agree,
      SpliceView.convex_local_extreme (convex_clippedRegion (convex_upperClosure T) H)
        op (at_ p col) (fun q m => (agree q m).symm)⟩
  · have near : A =ᶠ[𝓝 p] B := by
      filter_upwards [op.mem_nhds (at_ p col)] with q h using propext (agree q h)
    have closed (J : Finset Shortcut) : IsClosed (clippedRegion (upperClosure T) J) :=
      (isClosed_upperClosure T).inter (isClosed_iInter fun k => isClosed_iInter fun _ => k.halfplane_closed)
    rw [frontier,frontier,(closed H).closure_eq,(closed K).closure_eq]
    exact and_congr (agree p (at_ p col)) (not_congr near.mem_interior_iff)

end CreateShortcuts

end DCH.Merger

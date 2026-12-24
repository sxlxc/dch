module

public import DCH.Merger.ClippedRoof
public import DCH.Merger.RepairSelectedSite
import Mathlib.Tactic

/-! Instantiate ordinary construction sites directly on the finite geometric
shortcut region, with their domain and nonincidence checks made on the two
original hulls. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut}
namespace Overlay

def cap (T : Finset Point) (H : Finset Shortcut) (x : ℝ) : ℝ :=
  (insert (roof (UpperChain T) x) (H.image fun s => s.height x)).min' (Finset.insert_nonempty ..)

theorem clipped_column (p : Point) : p ∈ clippedRegion (upperClosure T) H ↔
    Spans (UpperChain T) p.1 ∧ p.2 ≤ cap T H p.1 := by
  rw [mem_clippedRegion,closure_iff_roof]
  simp [cap,Finset.le_min'_iff,and_assoc]

theorem discretize_span (x : ℝ) : Spans (UpperChain (discretize T H)) x ↔ Spans (UpperChain T) x := by
  constructor
  · intro h
    have inside := (closure_iff_roof (S := discretize T H) (p := (x,roof (UpperChain (discretize T H)) x))).mpr ⟨h,le_rfl⟩
    rw [discretize_exact] at inside; exact (clipped_column _ |>.mp inside).1
  · intro h
    have inside := (clipped_column (x,cap T H x)).mpr ⟨h,le_rfl⟩
    rw [←discretize_exact] at inside; exact (closure_iff_roof.mp inside).1

theorem discretize_height {x : ℝ} (dom : Spans (UpperChain T) x) :
    roof (UpperChain (discretize T H)) x = cap T H x := by
  have low := (closure_iff_roof (S := discretize T H) (p := (x,roof (UpperChain (discretize T H)) x))).mpr
    ⟨(discretize_span x).mpr dom,le_rfl⟩
  have high := (clipped_column (x,cap T H x)).mpr ⟨dom,le_rfl⟩
  rw [discretize_exact] at low; rw [←discretize_exact] at high
  exact (clipped_column _ |>.mp low).2.antisymm (closure_iff_roof.mp high).2

private theorem innerSpan_of_domain {L M : List Point} (incl : ∀ z, Spans L z → Spans M z) {x : ℝ}
    (h : InnerSpan L x) : InnerSpan M x := by
  obtain ⟨⟨a,h₁,lt⟩,⟨b,h₂,gt⟩⟩ := h
  obtain ⟨a',ha',le⟩ := (incl a.1 ⟨⟨a,h₁,le_rfl⟩,a,h₁,le_rfl⟩).1
  obtain ⟨b',hb',ge⟩ := (incl b.1 ⟨⟨b,h₂,le_rfl⟩,b,h₂,le_rfl⟩).2
  exact ⟨⟨a',ha',le.trans_lt lt⟩,b',hb',gt.trans_le ge⟩

theorem discretize_innerSpan (x : ℝ) : InnerSpan (UpperChain (discretize T H)) x ↔ InnerSpan (UpperChain T) x :=
  ⟨innerSpan_of_domain (fun z => (discretize_span z).mp),innerSpan_of_domain (fun z => (discretize_span z).mpr)⟩

end Overlay

theorem RoofSite.of_shortcuts {lo hi : ℝ} (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    (domT : ∀ x ∈ Icc lo hi, InnerSpan (UpperChain T) x) (domS : ∀ x ∈ Icc lo hi, Spans (UpperChain S) x)
    (ordinary : ∀ v ∈ upperVertices S, v.1 ∈ Icc lo hi → v ∉ upperHull T) :
    RoofSite S T (discretize T H) H lo hi := by
  refine ⟨discretize_exact ..,fun x h => (discretize_innerSpan x).mpr (domT x h),domS,?_⟩
  intro v hv range front
  have eq := clipped_classification cuts hv.1
  have closed : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
    (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
  rw [frontier,closed.closure_eq] at front
  apply ordinary v hv range
  rw [upperHull,frontier,(isClosed_upperClosure T).closure_eq]
  exact ⟨eq.1.mp front.1,fun inside => front.2 (eq.2.mpr inside)⟩

end DCH.Merger

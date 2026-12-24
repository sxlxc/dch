module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPinKeep
import Mathlib.Tactic

/-! Pin requests on the new chains fall inside the old active column intervals. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open Set Overlay Historical Exchange
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {left right : Point} {view : SpliceView} {own : SpliceView.AnchorOwners view}
  {ss us : List SiteData} {k : Shortcut}
  {q a b : Point} {z : SiteData}



def Needed (S T : Finset Point) (H : Finset Shortcut) (x : ℝ) :=
  ∃ e f : EdgeEquality S T H, x ∈ Icc e.point.1 f.point.1 ∧ x ∈ forwardZone S T H

variable {x₀ : ℝ}
namespace Cover
variable (m : Cover S V T H L view left right)
include m


theorem needed (hint : Needed S T H x₀) : Needed S V H x₀ := by
  obtain ⟨e,f,col,zone⟩ := hint
  refine ⟨m.backward e,m.backward f,col,?_⟩
  unfold forwardZone at *
  rw [m.discretized] at zone
  exact zone

theorem needed_reverse (pre : view.prefixPart ≠ []) (hint : Needed T S L x₀) : Needed V S L x₀ := by
  obtain ⟨e,f,col,zone⟩ := hint
  refine ⟨m.previous e,m.previous f,col,?_⟩
  change roof (UpperChain V) x₀ ≤ roof (UpperChain (discretize S L)) x₀
  change roof (UpperChain T) x₀ ≤ roof (UpperChain (discretize S L)) x₀ at zone
  by_cases side : x₀ < left.1 ∨ right.1 < x₀
  · rwa [m.same_roof pre side]
  push Not at side
  have member (a : EdgeEquality T S L) : a.point ∈ upperClosure (discretize S L) := by
    have front := a.facing
    rw [←discretize_exact] at front
    exact (isClosed_upperClosure _).closure_eq ▸ front.1
  have roofS : (x₀,roof (UpperChain (discretize S L)) x₀) ∈ upperClosure (discretize S L) :=
    closure_iff_roof.mpr ⟨span_between (member e) (member f) col,le_rfl⟩
  rw [discretize_exact] at roofS
  exact ((m.shield_new roofS.1 side).not_ge zone).elim

end Cover

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

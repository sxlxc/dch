module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Decision
import Mathlib.Tactic

/-! A transition of the requested polarity on the replacement chain
meets the forward part of the selected ray. The clipped chain may stop
the ray sooner. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed
open DisjointCoreCreate.Anchors
variable {S V T : Finset Point} {H : Finset Shortcut}
  {τ : Params} {high : Bool} {line : Line}
  {c : PointCertificate S V H} {q : PointCertificate S T H}
  {v : SpliceView} {l r p : Point}

variable {a b w : Loc} {data : Data} {sd : Bool}
open CutList


theorem strict_support (q : PointCertificate S T H)
    (edge : Adjacent (upperVertices T) l r) : q.origin.2 < edgeHeight l r q.origin.1 := by
  have inside : q.origin ∈ interior (upperClosure T) :=
    interior_mono (fun _ m => (mem_clippedRegion.mp m).1) q.inside
  obtain ⟨⟨⟨u,mu,lo⟩,y,my,hi⟩,up⟩ := interior_iff_roof.mp inside
  exact up.trans_le (upperEdge_support edge (q.origin.1,roof (UpperChain T) q.origin.1)
    (closure_iff_roof.mpr ⟨⟨⟨u,mu,lo.le⟩,y,my,hi.le⟩,le_rfl⟩))

abbrev Transition (high : Bool) (line : Line) (a b : Loc) : Bool :=
  (DisjointCoreTwoPhase.Scan.side line a == !high) &&
  (DisjointCoreTwoPhase.Scan.side line b == high)

theorem transition_iff (lt : (line.a.eval τ).1 < (line.b.eval τ).1)
    (sa : CorrectSign τ line a) (sb : CorrectSign τ line b) :
    Transition high line a b = true ↔
      Switch high (line.a.eval τ) (line.b.eval τ) (a.eval τ) (b.eval τ) := by
  rw [←test_iff lt sa sb]
  simp [Transition,test]

def trial (line : Line) (a b : Loc) : Exact.Query := ⟨line.a,line.b,a,b⟩

theorem raw_crossing (edge : Adjacent (upperVertices S) (line.a.eval τ) (line.b.eval τ))
    (org : (endpoint high line.a line.b).eval τ = q.origin)
    (raw : Adjacent (upperVertices T) (a.eval τ) (b.eval τ))
    (sw : Switch high (line.a.eval τ) (line.b.eval τ) (a.eval τ) (b.eval τ)) :
    ∃ x ∈ segment ℝ (a.eval τ) (b.eval τ), Exact.Intersection (trial line a b) τ x ∧
      (x ∈ clippedRegion (upperClosure T) H → x = facing q high) := by
  have sign :
      (0 < orientReal (line.a.eval τ) (line.b.eval τ) (a.eval τ) ∧
        orientReal (line.a.eval τ) (line.b.eval τ) (b.eval τ) ≤ 0) ∨
      (orientReal (line.a.eval τ) (line.b.eval τ) (a.eval τ) ≤ 0 ∧
        0 < orientReal (line.a.eval τ) (line.b.eval τ) (b.eval τ)) := by
    rw [heightSign edge.2.2.1,heightSign edge.2.2.1]
    have dx := sub_pos.mpr edge.2.2.1
    cases high
    · exact .inl ⟨mul_pos dx (sub_pos.mpr sw.1),
        mul_nonpos_of_nonneg_of_nonpos dx.le (sub_nonpos.mpr sw.2)⟩
    exact .inr ⟨mul_nonpos_of_nonneg_of_nonpos dx.le (sub_nonpos.mpr sw.1),
      mul_pos dx (sub_pos.mpr sw.2)⟩
  obtain ⟨t,⟨l,h⟩,on_⟩ := DisjointCoreTwoPhase.Scan.straddle sign
  let x := DisjointCoreTwoPhase.Scan.segmentAt (a.eval τ) (b.eval τ) t
  have seg : x ∈ segment ℝ (a.eval τ) (b.eval τ) :=
    ⟨1-t,t,sub_nonneg.mpr h,l,sub_add_cancel ..,rfl⟩
  have height := SpineCore.Init.Compare.on_line raw.2.2.1 seg
  have ct := contact edge.2.2.1 raw.2.2.1 height sw
  have ray : x.2 = edgeHeight (line.a.eval τ) (line.b.eval τ) x.1 := by
    rw [heightSign edge.2.2.1] at on_
    exact sub_eq_zero.mp ((mul_eq_zero.mp on_).resolve_left (sub_pos.mpr edge.2.2.1).ne')
  refine ⟨x,seg,DisjointCoreTwoPhase.Scan.intersection on_ ct.1 ct.2,fun mem =>
    DisjointCoreTwoPhase.Scan.exit_unique edge org ?_ on_ ⟨subset_closure mem,?_⟩⟩
  · by_contra wrong
    have far : if high then q.origin.1 ≤ x.1 else x.1 ≤ q.origin.1 := by
      cases high
      · exact le_of_not_ge wrong
      exact le_of_not_ge wrong
    exact (strict_support q raw).not_ge
      (beyond sw raw.2.2.1 far (on_ray edge org).2.1 ray height)
  intro inside
  have open_ : x ∈ interior (upperClosure T) :=
    interior_mono (fun _ m => (mem_clippedRegion.mp m).1) inside
  obtain ⟨⟨⟨u,mu,lo⟩,y,my,hi⟩,up⟩ := interior_iff_roof.mp open_
  have le := upperEdge_support raw (x.1,roof (UpperChain T) x.1)
    (closure_iff_roof.mpr ⟨⟨⟨u,mu,lo.le⟩,y,my,hi.le⟩,le_rfl⟩)
  exact up.not_ge (le.trans_eq height.symm)

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start

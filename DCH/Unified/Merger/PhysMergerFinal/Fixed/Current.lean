module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Owners
import Mathlib.Tactic

/-! Exact test using only current cuts. This remains valid even when
the old defining rows were freed during opening. -/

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

variable {f : Heap} {x : Point}

theorem safe_iff (pin : PinnedLane data f sd)
    (owners : CurrentOwners τ data sd)
    (valid : ∀ k ∈ data.cuts sd, (k.left.eval τ).1 < (k.right.eval τ).1)
    (region : clippedRegion (upperClosure T) (data.family τ sd) = clippedRegion (upperClosure T) H)
    (sg : Precise τ line data sd)
    (ma : a ∈ data.lane sd) (mb : b ∈ data.lane sd)
    (lt : (line.a.eval τ).1 < (line.b.eval τ).1)
    (adj : Adjacent (upperVertices T) (a.eval τ) (b.eval τ))
    (sw : Switch high (line.a.eval τ) (line.b.eval τ) (a.eval τ) (b.eval τ))
    (seg : x ∈ segment ℝ (a.eval τ) (b.eval τ))
    (hit : Exact.Intersection (trial line a b) τ x) :
    Safe data sd line high a b = true ↔ x ∈ clippedRegion (upperClosure T) H := by
  have signs := sg.2 a ma b mb
  have ev (k) (m : k ∈ data.cuts sd) :
      k.symbolic.evalOption τ = some ⟨k.left.eval τ,k.right.eval τ,valid _ m⟩ :=
    SymbolicCreate.SymShortcut.evalOption_eq_some rfl rfl
  rw [Safe,Bool.and_eq_true,Bool.and_eq_true,transition_iff lt (sg.1 _ ma) (sg.1 _ mb),
    and_iff_right sw,clear_iff pin ma valid hit signs,clear_iff pin mb valid hit signs,←region]
  constructor
  · rintro ⟨left,right⟩
    apply mem_clippedRegion.mpr
    refine ⟨(convex_upperClosure T).segment_subset adj.1.1 adj.2.1.1 seg,?_⟩
    intro cut m
    obtain ⟨k,mk,e⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp m)
    obtain rfl := Option.some.inj (e.symm.trans (ev _ mk))
    by_cases above : CutList.Above τ k a.point
    · exact left k mk ((owners a ma k mk).mpr above)
    by_cases beyond : CutList.Above τ k b.point
    · exact right k mk ((owners b mb k mk).mpr beyond)
    let sc : Shortcut := ⟨k.left.eval τ,k.right.eval τ,valid _ mk⟩
    have low : a.eval τ ∈ sc.halfplane :=
      le_of_not_gt (fun h => above ⟨sc,ev k mk,h⟩)
    have high : b.eval τ ∈ sc.halfplane :=
      le_of_not_gt (fun h => beyond ⟨sc,ev k mk,h⟩)
    exact sc.convex_halfplane.segment_subset low high seg
  intro paid
  have under (k) (mk : k ∈ data.cuts sd) :=
    (mem_clippedRegion.mp paid).2 _ (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨k,mk,ev _ mk⟩))
  exact ⟨fun k m _ => under k m,fun k m _ => under k m⟩

theorem selected_iff (pin : PinnedLane data f sd)
    (owners : CurrentOwners τ data sd)
    (valid : ∀ k ∈ data.cuts sd, (k.left.eval τ).1 < (k.right.eval τ).1)
    (region : clippedRegion (upperClosure T) (data.family τ sd) = clippedRegion (upperClosure T) H)
    (sg : Precise τ line data sd)
    (ma : a ∈ data.lane sd) (mb : b ∈ data.lane sd)
    (edge : Adjacent (upperVertices S) (line.a.eval τ) (line.b.eval τ))
    (org : (endpoint high line.a line.b).eval τ = q.origin)
    (adj : Adjacent (upperVertices T) (a.eval τ) (b.eval τ)) :
    Safe data sd line high a b = true ↔
      Switch high (line.a.eval τ) (line.b.eval τ) (a.eval τ) (b.eval τ) ∧
      (facing q high).2 = edgeHeight (a.eval τ) (b.eval τ) (facing q high).1 := by
  have lt := edge.2.2.1
  have step := transition_iff (high:=high) lt (sg.1 a ma) (sg.1 b mb)
  by_cases sw : Switch high (line.a.eval τ) (line.b.eval τ) (a.eval τ) (b.eval τ)
  · obtain ⟨x,seg,hit,current⟩ := raw_crossing edge org adj sw
    rw [safe_iff pin owners valid region sg ma mb lt adj sw seg hit,and_iff_right sw]
    constructor
    · intro mem
      rw [←current mem]
      exact SpineCore.Init.Compare.on_line adj.2.2.1 seg
    intro touch
    have ray := (on_ray edge org).1
    have ct := contact lt adj.2.2.1 touch sw
    have same : x = facing q high := hit.2.symm.trans
      (DisjointCoreTwoPhase.Scan.intersection
        (by rw [heightSign lt,ray,sub_self,mul_zero]) ct.1 ct.2).2
    rw [same]
    exact clipped q high
  simp [Safe,step,sw]

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start

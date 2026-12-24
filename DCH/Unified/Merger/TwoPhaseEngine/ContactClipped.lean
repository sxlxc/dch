module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactExchange
public import DCH.Unified.Merger.TwoPhaseEngine.ContactClearance
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open Set Refine
open GuardWindowBridge Schedule
variable {S T U : Finset Point} {H : Finset Shortcut} {e : EdgeEquality S T H}
  {x : Data} {sd : Bool} {loc : Point → Loc} {lo hi : ℝ} {a : Event} {xs : List Event}
  {bank : State}


private theorem chord_edge_eq {c d q : Point} (hcd : c.1 < d.1) (hq : q ∈ segment ℝ c d) :
    q.2 = edgeHeight c d q.1 := by
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := hq
  change u*c.2+v*d.2 = edgeHeight c d (u*c.1+v*d.1)
  unfold edgeHeight edgeSlope
  field_simp [(sub_pos.mpr hcd).ne']
  linear_combination c.1 * d.2 * -huv + c.2 * d.1 * huv

structure VisiblePiece (T : Finset Point) (H : Finset Shortcut) (u v z a b : Point) : Prop where
  edge : Adjacent (ClippedChain T H) a b
  left : a ∈ segment ℝ u v
  right : b ∈ segment ℝ u v
  strict : z.1 ∈ Ioo a.1 b.1
  hit : z ∈ openSegment ℝ a b

/-- A visible face can end at a virtual corner on either side. Both ends
belong to the very same original edge as the transverse contact. -/
theorem clipped_edge (miss : e.point ∉ ClippedChain T H)
    (model : RoofSite S T (discretize T H) H lo hi) (range : e.point.1 ∈ Icc lo hi)
    {u v : Point} (adj : Adjacent (upperVertices T) u v) (hit : e.point ∈ segment ℝ u v) :
    ∃ a b, VisiblePiece T H u v e.point a b := by
  have eq : ClippedChain T H = upperVertices (discretize T H) := by
    simp only [upperVertices,ClippedChain,discretize_exact]
  obtain ⟨⟨l,ml,ll⟩,r,mr,rr⟩ := model.outerSpan _ range
  obtain ⟨a,b,edge,_,_,low,high⟩ := exists_adjacent_transition
    (mem_upperChain.mp ml) (mem_upperChain.mp mr) (ll.trans rr)
    (fun z => z.1 ≤ e.point.1) (fun z => e.point.1 < z.1) ll.le rr.not_ge
    (fun _ _ _ => le_or_gt _ _)
  have mid : a.1 < e.point.1 := by
    refine lt_of_le_of_ne low fun same => ?_
    have y := RoofSite.vertex_height edge.1
    rw [same,←model.frontier_height e.facing range] at y
    apply miss
    rw [eq,←Prod.ext same y]
    exact edge.1
  have along := mem_openSegment_of_edgeHeight mid high
    ((model.frontier_height e.facing range).trans (edge_roof edge ⟨mid.le,high.le⟩))
  rw [←eq] at edge
  have ma := (mem_clippedRegion.mp edge.1.1).1
  have mb := (mem_clippedRegion.mp edge.2.1.1).1
  have line := support_chord edge.2.2.1 ma mb (openSegment_subset_segment ℝ _ _ along)
    ⟨mid,high⟩ adj (chord_edge_eq adj.2.2.1 hit)
  have pos := Exterior.segment_column adj.2.2.1.le hit
  have left : u.1 ≤ a.1 := by
    refine le_of_not_gt fun lt => ?_
    have bad := upperVertex_strictly_above_chord adj.1 ma mb lt (pos.1.trans_lt high)
    rw [line] at bad
    simp [edgeHeight] at bad
  have right : b.1 ≤ v.1 := by
    refine le_of_not_gt fun lt => ?_
    have bad := upperVertex_strictly_above_chord adj.2.1 ma mb (mid.trans_le pos.2) lt
    rw [line] at bad
    exact bad.ne (Edge.on_right (e:=⟨u,v⟩) (.inl adj.2.2.1)).2.symm
  refine ⟨a,b,edge,?_,?_,⟨mid,high⟩,along⟩
  · have y : a.2 = edgeHeight u v a.1 := by rw [←line];simp [edgeHeight]
    rcases left.eq_or_lt with same|lt
    · rw [Edge.at_left (e:=⟨u,v⟩) ⟨⟨left,edge.2.2.1.le.trans right⟩,y⟩ same.symm]
      exact left_mem_segment ..
    exact openSegment_subset_segment ℝ _ _ (mem_openSegment_of_edgeHeight lt
      (edge.2.2.1.trans_le right) y)
  have y := (Edge.on_right (e:=⟨a,b⟩) (.inl edge.2.2.1)).2.trans (line b.1)
  rcases right.eq_or_lt with same|lt
  · rw [show b = v from Prod.ext same (y.trans (by
      rw [same];exact (Edge.on_right (e:=⟨u,v⟩) (.inl adj.2.2.1)).2.symm))]
    exact right_mem_segment ..
  exact openSegment_subset_segment ℝ _ _ (mem_openSegment_of_edgeHeight
    (left.trans_lt edge.2.2.1) lt y)

theorem covered_edge (cover : ClippedChain T H ⊆ upperVertices T)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (model : RoofSite S T (discretize T H) H lo hi) (range : e.point.1 ∈ Icc lo hi)
    {u v : Point} (adj : Adjacent (upperVertices T) u v) (hit : e.point ∈ segment ℝ u v) :
    Adjacent (ClippedChain T H) u v ∧ e.point.1 ∈ Ioo u.1 v.1 := by
  have miss : e.point ∉ ClippedChain T H := by
    intro m
    have p := upperVertices_subset T (cover m)
    exact no_partner_boundary (S:=T) (T:=S) (by rw [Finset.union_comm];exact gp) p
      (Finset.disjoint_left.mp dis.symm p) e.front
  obtain ⟨a,b,h⟩ := clipped_edge miss model range adj hit
  have old := adjacent_of_front (cover h.edge.1) (cover h.edge.2.1)
    (openSegment_subset_segment ℝ _ _ h.hit) h.strict ((front_unchanged cuts e.inner).mp e.facing)
  have l := Exterior.segment_column adj.2.2.1.le h.left
  have r := Exterior.segment_column adj.2.2.1.le h.right
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (event_edge_unique upperVertex_x_injective old adj .finite
    (x:=e.point.1) h.strict ⟨l.1.trans_lt h.strict.1,h.strict.2.trans_le r.2⟩)
  exact ⟨h.edge,h.strict⟩

end DCH.Unified.Merger.TwoPhaseEngine.Contact

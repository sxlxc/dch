module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Geometry
public import DCH.Unified.Merger.SpineFront.PostFront
public import DCH.Merger.StablePartner
public import DCH.Merger.ExteriorCuts
import Mathlib.Tactic

/-! Lane rows distinguish the two search nodes even if a locator is virtual. The clipping shortcut family can be dropped at a true meeting. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open scoped Classical
set_option maxHeartbeats 800000


open PointerMachine HeapFrame DCH.Merger Overlay
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp
open TieBookWrapper (Heap Row bit)
open GuardWindowBridge.Schedule CrossingWire

variable {x : Data} {h : Heap} {b : Bool} {a c l r : Loc} {j : Event}
  {A : Inputs} {τ : Params} {q : Edges} {H : Finset Shortcut}

theorem lane_side (lane : SpineFront.LaneRows h b (x.lane b)) (mem : a ∈ x.lane b) :
    a.side = b ∧ ∃ row, h.lookup a.addr = some row ∧ row 4 = bit b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨side,_,⟨row,lk,_,_,_,_,idx,_⟩,_⟩ := lane.cells _ hi
  exact ⟨side,_,lk,idx⟩

theorem lane_node (tag : TaggedLane.Tagged h (x.lane b) (x.jump b)) (mem : a ∈ x.lane b) :
    ∃ row, h.lookup a.node = some row ∧ row 7 = .ptr a.addr := by
  obtain ⟨p,s,eq⟩ := List.append_of_mem mem
  obtain ⟨_,_,_,_,read⟩ := TaggedLane.read tag eq
  exact ⟨_,read,rfl⟩

theorem different (lane : ∀ d, SpineFront.LaneRows h d (x.lane d))
    (tag : ∀ d, TaggedLane.Tagged h (x.lane d) (x.jump d))
    (ma : a ∈ x.lane (!b)) (mc : c ∈ x.lane b) : a.node ≠ c.node := by
  intro eq
  obtain ⟨_,ld,ap⟩ := lane_node (tag _) ma
  obtain ⟨_,rd,cp⟩ := lane_node (tag _) mc
  rw [eq] at ld
  obtain rfl := Option.some.inj (ld.symm.trans rd)
  have addr := Word.ptr.inj (ap.symm.trans cp)
  obtain ⟨_,_,la,sa⟩ := lane_side (lane _) ma
  obtain ⟨_,_,lc,sc⟩ := lane_side (lane _) mc
  rw [addr] at la
  obtain rfl := Option.some.inj (la.symm.trans lc)
  have bad := sa.symm.trans sc
  cases b <;> norm_num [bit] at bad

theorem matching_edges {S T : Finset Point} {a b : Point}
    (e : EdgeEquality S T H) (adj : Adjacent (upperVertices S) a b)
    (mark : e.point ∈ segment ℝ a b) : (a,b) = (e.l,e.r) := by
  have along := Exterior.segment_column adj.2.2.1.le mark
  exact event_edge_unique upperVertex_x_injective adj e.edge .finite (x:=e.point.1)
    ⟨lt_of_le_of_ne along.1 (e.no_vertex adj.1),lt_of_le_of_ne along.2 (e.no_vertex adj.2.1).symm⟩
    e.column

theorem wire_geometry
    (e : EdgeEquality (A.side (!b)).toFinset (A.side b).toFinset H)
    (f : EdgeEquality (A.side b).toFinset (A.side (!b)).toFinset ∅)
    (same : f.point = e.point)
    (cuts : ∀ k ∈ H, k.Local (upperClosure (A.side (!b)).toFinset) (upperClosure (A.side b).toFinset))
    (sa : q.a.side = !b) (sc : q.c.side = b)
    (lo : q.a.eval τ = e.l) (hi : q.b.eval τ = e.r)
    (adj : Adjacent (upperVertices (A.side b).toFinset) (q.c.eval τ) (q.d.eval τ))
    (mark : e.point ∈ segment ℝ (q.c.eval τ) (q.d.eval τ))
    (side : l.side = q.source.side)
    (left : (l.eval τ).1 < e.point.1) (right : e.point.1 < (r.eval τ).1) :
    Geometry q τ A l r := by
  let e' : EdgeEquality (A.side (!b)).toFinset (A.side b).toFinset ∅ :=
    ⟨e.point,e.l,e.r,e.edge,e.along,e.column,by
      simpa [clippedRegion,upperHull] using (front_unchanged cuts e.inner).mp e.facing⟩
  have other := matching_edges f adj (by rw [same];exact mark)
  refine ⟨side,?_⟩
  rw [side]
  cases eq : q.east
  · rw [show q.source.side = !b by simpa [Edges.source,eq] using sa,Bool.not_not]
    simp only [Edges.source,Edges.target,Edges.lowerEnds,Edges.upperEnds,eq,Bool.false_eq_true,
      ite_false]
    exact ⟨e',f,same.symm,lo,(Prod.mk.inj other).2,other,Prod.ext lo hi,left,right⟩
  rw [show q.source.side = b by simpa [Edges.source,eq] using sc]
  simp only [Edges.source,Edges.target,Edges.lowerEnds,Edges.upperEnds,eq,ite_true]
  exact ⟨f,e',same,(Prod.mk.inj other).1,hi,Prod.ext lo hi,other,by rw [same];exact left,
    by rw [same];exact right⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket

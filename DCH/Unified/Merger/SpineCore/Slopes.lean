module
public import DCH.Unified.Merger.SpineCore.Columns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Axis
open Overlay Historical Seeding Exchange Set
open DisjointCoreWindow.History (Ranges Corresponds)
variable {S T : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable S}
  {other : CandidateTable T} {t : Params} {c : Columns} {d : Bool}
  {e f : EdgeEquality S T G} {i j : EdgeEquality T S K}
  {l h : ℝ} {xs ys zs : List SiteData}

def Opens (e : EdgeEquality S T G) (i : EdgeEquality T S K) :=
  edgeSlope e.l e.r < edgeSlope i.l i.r

theorem at_end (eq : i.point = e.point) (lt : l < e.point.1)
    (below : Below T S l e.point.1) : Opens e i := by
  have a := Compare.on_line e.edge.2.2.1 e.along
  have b := Compare.on_line i.edge.2.2.1 i.along
  have m := i.column
  rw [eq] at b m
  obtain ⟨z,p,q⟩ := exists_between (max_lt lt (max_lt e.column.1 m.1))
  obtain ⟨x,y⟩ := max_lt_iff.mp p
  have less := below z ⟨x,q⟩
  rw [edge_roof i.edge ⟨(max_lt_iff.mp y).2.le,(q.trans m.2).le⟩,
    edge_roof e.edge ⟨(max_lt_iff.mp y).1.le,(q.trans e.column.2).le⟩] at less
  unfold Opens
  by_contra! neg
  unfold edgeHeight at a b less
  nlinarith [mul_nonneg (sub_nonneg.mpr neg) (sub_nonneg.mpr q.le)]

theorem at_start (eq : i.point = e.point) (lt : e.point.1 < h)
    (below : Below S T e.point.1 h) : Opens e i := by
  have a := Compare.on_line e.edge.2.2.1 e.along
  have b := Compare.on_line i.edge.2.2.1 i.along
  have m := i.column
  rw [eq] at b m
  obtain ⟨z,p,q⟩ := exists_between (lt_min lt (lt_min e.column.2 m.2))
  obtain ⟨x,y⟩ := lt_min_iff.mp q
  have less := below z ⟨p,x⟩
  rw [edge_roof i.edge ⟨(m.1.trans p).le,(lt_min_iff.mp y).2.le⟩,
    edge_roof e.edge ⟨(e.column.1.trans p).le,(lt_min_iff.mp y).1.le⟩] at less
  unfold Opens
  by_contra! neg
  unfold edgeHeight at a b less
  nlinarith [mul_nonneg (sub_nonneg.mpr neg) (sub_nonneg.mpr p.le)]

theorem first {a b : Point} (nest : Rim.Nested S T a b) (w : Strip e f i j)
    (range : ∀ v : EdgeEquality S T G, v.point.1 ∈ Icc e.point.1 f.point.1) :
    Opens e i := by
  have start := nest.lower _ (upperVertices_subset _ i.edge.1)
  have lt : a.1 < e.point.1 := by rw [←w.lo];exact start.trans_lt i.column.1
  have low := (RoofSite.vertex_height nest.left).symm.trans_lt (interior_iff_roof.mp nest.low).2
  apply at_end w.lo lt
  intro z mz
  by_contra! opp
  obtain ⟨q,p,one,two⟩ := sign_change (upperChain_increasing S) (upperChain_increasing T)
    mz.1.le (.inr ⟨low.le,opp⟩)
  have end_ := p.2.trans_lt mz.2
  obtain ⟨_,u,mu,hu⟩ := (w.domains _ ⟨le_rfl,w.width.le⟩).1
  obtain ⟨_,v,mv,hv⟩ := (w.domains _ ⟨le_rfl,w.width.le⟩).2
  obtain ⟨s,ms,hs⟩ := (interior_iff_roof.mp nest.low).1.1
  have sx : Spans (UpperChain S) q.1 :=
    ⟨⟨s,ms,hs.le.trans p.1⟩,u,mu,(end_.trans hu).le⟩
  have tx : Spans (UpperChain T) q.1 :=
    ⟨⟨a,mem_upperChain.mpr nest.left,p.1⟩,v,mv,(end_.trans hv).le⟩
  obtain ⟨g,eq⟩ := gate_edge w.toGeometry (meeting_gate w.gp w.dis sx tx (one.symm.trans two))
  exact end_.not_ge ((range g).1.trans_eq eq)

end Axis

end DCH.Unified.Merger.SpineCore.Init

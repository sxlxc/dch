module

public import DCH.Merger.InitialDirectional
public import DCH.Merger.ExchangeReady
import Mathlib.Tactic

/-! Identify consecutive crossings by their columns. The two sweeps
may attach different edge labels to a crossing. Ordering and completeness
suffice to pair the output, including when a gate column is repeated. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Seeding
open Exchange MarkerGap
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

variable {e f : EdgeEquality S T G} {x y : EdgeEquality T S K}
  {l h z : ℝ}

def present (L : List Gate) (u : ℝ) := ∃ a∈L,a.point.1=u

theorem neighboring {L : List Gate}
    (ord : L.Pairwise (fun a b => a.point.1≤b.point.1)) (pos : l<h)
    (lo : present L l) (hi : present L h) (gap : ∀u∈Ioo l h, ¬present L u) :
    ∃ a b,(a,b)∈neighbors L ∧ a.point.1=l ∧ b.point.1=h := by
  induction L using neighbors.induct with
  | case1 a b bs ih =>
    obtain ⟨lead,tail⟩ := List.pairwise_cons.mp ord
    have vb : present (b::bs) h := by
      obtain ⟨v,hv,eq⟩ := hi
      rcases List.mem_cons.mp hv with rfl|mem
      · obtain ⟨u,hu,eq'⟩ := lo
        have before : u.point.1<v.point.1 := by rwa [eq',eq]
        rcases List.mem_cons.mp hu with rfl|h'
        · exact before.false.elim
        · exact (before.not_ge (lead _ h')).elim
      · exact ⟨v,mem,eq⟩
    by_cases u : present (b::bs) l
    · obtain ⟨p,q,m,pa,qb⟩ := ih tail u vb (fun t bt ⟨v,mv,vx⟩ => gap _ bt ⟨v,.tail _ mv,vx⟩)
      exact ⟨p,q,.tail _ m,pa,qb⟩
    obtain ⟨v,hv,eq⟩ := lo
    rcases List.mem_cons.mp hv with rfl|hv
    · have left : l<b.point.1 := lt_of_le_of_ne (eq ▸ lead b List.mem_cons_self)
        (fun same => u ⟨b,List.mem_cons_self,same.symm⟩)
      have right : b.point.1≤h := by
        obtain ⟨v,m,eq'⟩ := vb
        rcases List.mem_cons.mp m with rfl|mem
        · exact eq'.le
        exact ((List.pairwise_cons.mp tail).1 _ mem).trans_eq eq'
      exact ⟨_,_,List.mem_cons_self,eq,right.antisymm (le_of_not_gt
        (fun t => gap _ ⟨left,t⟩ ⟨b,.tail _ List.mem_cons_self,rfl⟩))⟩
    · exact (u ⟨v,hv,eq⟩).elim
  | case2 a hn =>
    cases a with
    | nil => simp [present] at lo
    | cons a tail =>
      cases tail with
      | nil =>
        simp [present] at lo hi
        exact (pos.ne (lo.symm.trans hi)).elim
      | cons => exact (hn _ _ _ rfl).elim

def gateList (S T : Finset Point) := gates (UpperChain S) (UpperChain T)

theorem gate_edge (geo : Geometry S T G K) (hit : present (gateList S T) z) :
    ∃ i : X,i.point.1=z := by
  obtain ⟨a,ha,at_⟩ := hit
  obtain ⟨⟨i,hi⟩,_,_⟩ := gate_valid geo.gp geo.dis ha
  exact ⟨⟨i.point,i.l,i.r,i.edge,i.along,i.column,(front_unchanged geo.front i.inner).mpr
    ((front_unchanged (fun _ m => False.elim (Finset.notMem_empty _ m)) i.inner).mp i.facing)⟩,
    (congrArg Prod.fst hi).trans at_⟩

theorem meeting_gate (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (sa : Spans (UpperChain S) z) (sb : Spans (UpperChain T) z)
    (eq : roof (UpperChain S) z=roof (UpperChain T) z) : present (gateList S T) z := by
  obtain ⟨j,mem,hit⟩ := (meetings_correct (upperChain_increasing S) (upperChain_increasing T)
    (z,roof (UpperChain S) z)).mpr ⟨(graph_roof (upperChain_increasing S) _).mpr ⟨sa,rfl⟩,
      (graph_roof (upperChain_increasing T) _).mpr ⟨sb,eq⟩⟩
  have one := meeting_single gp dis mem
  exact ⟨.finite j,gate_finite_mem.mpr mem,hit.1.1.antisymm (hit.1.2.trans_eq one.symm)⟩

theorem common (w : Strip e f x y) (i : X) (mem : i.point.1∈Icc e.point.1 f.point.1) :
    roof (UpperChain S) i.point.1=roof (UpperChain T) i.point.1 := by
  obtain ⟨j,same⟩ := w.toGeometry.cross w.lo w.hi i mem
  have ht := j.height
  rw [same] at ht
  exact i.height.symm.trans ht

theorem gate_iff (w : Strip e f x y) (mem : z∈Icc e.point.1 f.point.1) :
    present (gateList S T) z ↔ roof (UpperChain S) z=roof (UpperChain T) z := by
  constructor
  · intro hit
    obtain ⟨i,rfl⟩ := gate_edge w.toGeometry hit
    exact common w i mem
  · obtain ⟨hs,ht⟩ := w.domains _ mem
    have spans {L : List Point} (m : InnerSpan L z) : Spans L z := by
      obtain ⟨⟨u,mu,lt⟩,v,mv,gt⟩ := m
      exact ⟨⟨u,mu,lt.le⟩,v,mv,gt.le⟩
    exact meeting_gate w.gp w.dis (spans hs) (spans ht)

end Seeding

end DCH.Merger

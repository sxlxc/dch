module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossRows
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecEdges
import Mathlib.Tactic

/-! A crossing descriptor determines the actual neighboring locators on both lanes. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate SpineCore DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

open DisjointCoreCreate.Relabel DCH.Merger PerturbCmp Filter DisjointCoreFront
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
namespace ArchiveNames
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z y : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}
  {tab : IncidentTable} {j : Fin 10} {o : OwnerRec}

variable {τ : Params} {A B I J : Inputs} {left right : Line} {v : Loc} {w : Data}

private theorem agree {S T : Finset Point} {a b : Point}
    (e : EdgeEquality S T ∅) (adj : Adjacent (upperVertices S) a b)
    (along : e.point ∈ _root_.segment ℝ a b) : (a,b) = (e.l,e.r) := by
  have span : a.1 ≤ e.point.1 ∧ e.point.1 ≤ b.1 := by
    have le := adj.2.2.1.le
    obtain ⟨i,j,hi,hj,add,h⟩ := along
    rw [←h]
    change a.1 ≤ i*a.1+j*b.1 ∧ i*a.1+j*b.1 ≤ b.1
    constructor
    · nlinarith [congrArg (· * a.1) add,mul_nonneg hj (sub_nonneg.mpr le)]
    nlinarith [congrArg (· * b.1) add,mul_nonneg hi (sub_nonneg.mpr le)]
  by_contra ne
  rcases edges_ordered upperVertex_x_injective adj e.edge ne with h|h
  · exact e.column.1.not_ge (span.2.trans h)
  exact e.column.2.not_ge (h.trans span.1)

structure Supports (x : Data) (z : SiteData) (o : OwnerRec) (l r : Line) : Prop where
  lo : z.lo.line = some l
  hi : z.hi.line = some r
  low : z.lo.kind = .equality
  high : z.hi.kind = .equality
  side : o.left.side = z.polarity
  empty : z.inner = []
  west : z.lo.vertex = o.leftSrc
  east : z.hi.vertex = o.rightSrc
  lb : l.b = o.rightSrc
  ra : r.a = o.leftSrc
  pairs : Codec.Quartet x o r.b l.a

theorem supports (order : ∀ d, (x.lane d).map (Loc.eval τ) = UpperChain (J.side d).toFinset)
    (nd : (x.all.map (Loc.eval τ)).Nodup)
    (hit : atCrossing τ J z.polarity z o)
    (live : ∀ e ∈ [z.lo,z.hi], ∀ l ∈ e.line, l.a ∈ x.all ∧ l.b ∈ x.all)
    (lo : o.leftSrc ∈ x.all) (hi : o.rightSrc ∈ x.all) : ∃ l r, Supports x z o l r := by
  obtain ⟨empty,side,west,east,e,f,eq,low,high,_⟩ := hit
  obtain ⟨k₁,src,l,ml,ladj,lal⟩ := low
  obtain ⟨k₂,dst,r,mr,radj,ral⟩ := high
  rw [eq] at lal
  rw [←eq] at ral
  obtain ⟨lp,lq⟩ := Prod.mk.inj (agree f ladj lal)
  obtain ⟨rp,rq⟩ := Prod.mk.inj (agree e radj ral)
  obtain ⟨la,lb⟩ := live _ List.mem_cons_self l ml
  obtain ⟨ra,rb⟩ := live _ (.tail _ List.mem_cons_self) r mr
  rw [west] at src
  rw [east] at dst
  have L : l.b = o.rightSrc := List.inj_on_of_nodup_map nd lb hi (lq.trans dst.symm)
  have R : r.a = o.leftSrc := List.inj_on_of_nodup_map nd ra lo (rp.trans src.symm)
  refine ⟨l,r,ml,mr,k₁,k₂,side,empty,west,east,L,R,?_⟩
  constructor
  · obtain ⟨a,b,adj,p,q⟩ := from_adjacent (order _) radj
    rw [side,←R,←List.inj_on_of_nodup_map nd (inAll adj.mem.1) ra p,
      ←List.inj_on_of_nodup_map nd (inAll adj.mem.2) rb q]
    exact adj
  obtain ⟨a,b,adj,p,q⟩ := from_adjacent (order _) ladj
  rw [side,←L,←List.inj_on_of_nodup_map nd (inAll adj.mem.1) la p,
    ←List.inj_on_of_nodup_map nd (inAll adj.mem.2) lb q]
  exact adj

end ArchiveNames
end DCH.Unified.Merger.PhysMergerFinal.Finish

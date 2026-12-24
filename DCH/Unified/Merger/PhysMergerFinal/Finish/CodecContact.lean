module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecEdges
import Mathlib.Tactic

/-! Both fields of the crossing header retain their old incident lines, including when one or both bridge contacts move. -/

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

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


open SpineCore.Init

include w in
theorem Repaired.polarity (m : o ∈ DisjointCoreFront.owners x) :
    (reowner ll rr o).left.side = o.left.side := by
  rcases w.owners m with ⟨_,_,eq⟩|⟨_,_,_,_,_,_,_,hit,eq⟩
  · rw [eq]
  rw [eq];exact hit.left

theorem proper_of_owner {q : OwnerRec} (can : q.canonical τ B)
    (small : ∃ a b, Rim.Nested B.left.toFinset B.right.toFinset a b) :
    DisjointCoreCreate.Bridge.Proper (B.side q.left.side).toFinset
      (B.side (!q.left.side)).toFinset (q.left.eval τ) (q.right.eval τ)
      (q.leftSrc.eval τ) (q.rightSrc.eval τ) := by
  obtain ⟨a,b,n⟩ := small
  obtain ⟨opp,ev⟩ := can
  rw [opp] at ev
  cases h : q.left.side <;> rw [h] at ev
  · exact DisjointCoreCreate.Bridge.west n ev
  exact DisjointCoreCreate.Bridge.east n ev

theorem same_abscissa {p q a b c d : Point} (neq : edgeSlope a b < edgeSlope c d)
    (x : p.2 = edgeHeight a b p.1) (y : p.2 = edgeHeight c d p.1)
    (u : q.2 = edgeHeight a b q.1) (v : q.2 = edgeHeight c d q.1) : p.1 = q.1 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr neq.ne)
  unfold edgeHeight at *
  linarith

theorem Preserved.crossing (fixed : Preserved o τ A B) (old : atCrossing τ A d z o)
    {q : OwnerRec} (side : q.left.side = o.left.side)
    (left : q.leftSrc = o.leftSrc) (right : q.rightSrc = o.rightSrc)
    (can : q.canonical τ B)
    (small : ∃ a b, Rim.Nested B.left.toFinset B.right.toFinset a b) :
    atCrossing τ B d (revise ll rr z) q := by
  obtain ⟨empty,pol,lo,hi,e,i,same,low,high,_⟩ := old
  subst d
  obtain ⟨lk,lv,l,lm,la,lc⟩ := low
  obtain ⟨hk,hv,r,rm,ra,rc⟩ := high
  have src : o.leftSrc.eval τ = e.l := lo ▸ lv
  have dst : o.rightSrc.eval τ = i.r := hi ▸ hv
  have west := fixed.left _ _ src.symm e.edge
  have east := fixed.right _ _ dst.symm i.edge
  have proper := proper_of_owner can small
  rw [left,right,side,src,dst] at proper
  obtain ⟨a,b,p,west',east',_,_,xl,xr,slope,span⟩ := proper
  have ea := (Prod.mk.inj (same_edge west' west (.inl rfl))).2
  have ib := (Prod.mk.inj (same_edge east' east (.inr rfl))).1
  subst a b
  have xe := Compare.on_line e.edge.2.2.1 e.along
  have xi := Compare.on_line i.edge.2.2.1 i.along
  have col := i.column
  rw [←same] at xi col
  rw [same_abscissa slope xl xr xe xi] at span
  obtain ⟨j,k,ep,ip,el,er,il,ir⟩ :=
    DisjointCoreCreate.Bridge.equalities west east e.column col xe xi
  refine ⟨empty,side,lo.trans left.symm,hi.trans right.symm,j,k,ep.trans ip.symm,?_,?_,?_⟩
  · have m := Exterior.segment_column la.2.2.1.le lc
    rw [same] at m
    obtain ⟨le,ri⟩ := Cross.at_column (e:=i) la m
    refine ⟨lk,?_,l,lm,?_,?_⟩
    · rw [el];exact lv
    · rw [le,ri];exact east
    rw [ep];exact lc
  · have m := Exterior.segment_column ra.2.2.1.le rc
    rw [←same] at m
    obtain ⟨le,ri⟩ := Cross.at_column (e:=e) ra m
    refine ⟨hk,?_,r,rm,?_,?_⟩
    · rw [ir];exact hv
    · rw [le,ri];exact west
    rw [ip,same];exact rc
  rw [ep]; exact span

include w
theorem Repaired.crossing (m : z ∈ x.archive d) (own : z.owner = some o) :
    ∀ᶠ τ in levels, atCrossing τ (painted τ J G) d (revise ll rr z) (reowner ll rr o) := by
  have mo : o ∈ DisjointCoreFront.owners x := by
    apply List.mem_filterMap.mpr
    refine ⟨z,?_,own⟩
    cases d
    · exact List.mem_append_left _ m
    exact List.mem_append_right _ m
  have prep := w.prepared
  filter_upwards [prep.inside.layout.logical.cert,w.preserved mo,w.edge mo,
    Seek.nested prep.inside.call.pivot.2.2.2 G] with τ prev fixed now small
  exact fixed.crossing ((prev.directions d).crossings z m o own) (w.polarity mo)
    (reowner_sources _ _ _ false) (reowner_sources _ _ _ true) now.1 small

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

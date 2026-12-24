module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecVisible
import Mathlib.Tactic

/-! The outside source uniquely labels a mixed union edge. The labels of the new edges already occur on the old hull. -/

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


namespace Source
variable {e u : Point × Point} {a c : Point}

structure Label (A : Inputs) (e : Point × Point) (a : Point) : Prop where
  edge : Adjacent (upperVertices A.points) e.1 e.2
  event : ∃ d, e.1 ∈ (A.side d).toFinset ∧ e.2 ∈ (A.side (!d)).toFinset ∧
    ∃ b, BridgeEvent (A.side d).toFinset (A.side (!d)).toFinset e.1 e.2 a b

theorem Label.span (w : Label A e a) : a.1 ∈ Ico e.1.1 e.2.1 := by
  obtain ⟨d,l,r,b,ev⟩ := w.event
  have adj := w.edge
  rw [←Start.Ticket.sides A d] at adj
  obtain ⟨_,_,ha,lt,hb,_⟩ := ev.sources adj l r
  exact ⟨ha,lt.trans_le hb⟩

theorem Label.determined (w : Label A e a) (v : Label A u a) : e = u := by
  by_contra ne
  rcases edges_ordered upperVertex_x_injective w.edge v.edge ne with lt|lt
  · exact w.span.2.not_ge (lt.trans v.span.1)
  exact v.span.2.not_ge (lt.trans w.span.1)

theorem Label.unique (w : Label A e a) (v : Label A e c)
    (apart : Disjoint A.left.toFinset A.right.toFinset) : a = c := by
  obtain ⟨d,l,r,b,ev⟩ := w.event
  obtain ⟨d',l',_,b',ev'⟩ := v.event
  obtain rfl := side_for apart l l'
  have adj := w.edge
  rw [←Start.Ticket.sides A d] at adj
  obtain ⟨av,_,_,_,_,ah,_⟩ := ev.sources adj l r
  obtain ⟨cv,_,_,_,_,ch,_⟩ := ev'.sources adj l r
  have ac := (ev'.covers adj l r (Ico_subset_Icc_self w.span)).1 av ah
  have ca := (ev.covers adj l r (Ico_subset_Icc_self v.span)).1 cv ch
  exact upperVertex_x_injective av cv (le_antisymm ac.2 ca.2)

theorem initial (pad : TieBookWrapper.Padded J A) (gp : GeneralPosition A.points)
    (m : e ∈ (initialBridges A.left A.right).1) : ∃ a, Label A e a := by
  obtain ⟨adj,other⟩ := (initialBridges_correct A pad.legal e.1 e.2).mp m
  have left := Finset.mem_union.mp (upperVertices_subset _ adj.1)
  have right := Finset.mem_union.mp (upperVertices_subset _ adj.2.1)
  by_cases rt : e.2 ∈ A.left
  · simp [Merger.chooseSide,rt,Inputs.side] at other
    have l := left.resolve_left (by simpa using other)
    have eq : A.right.toFinset ∪ A.left.toFinset = A.points := Finset.union_comm ..
    obtain ⟨x,y,ev⟩ := DisjointCoreCreate.Bridge.event (by rw [eq];exact gp) pad.apart.symm
      (by rw [eq];exact adj) l (List.mem_toFinset.mpr rt)
    exact ⟨x,adj,true,l,List.mem_toFinset.mpr rt,y,ev⟩
  simp [Merger.chooseSide,rt,Inputs.side] at other
  have l := left.resolve_right (by simpa using other)
  have u := right.resolve_left (by simpa using rt)
  obtain ⟨x,y,ev⟩ := DisjointCoreCreate.Bridge.event gp pad.apart adj l u
  exact ⟨x,adj,false,l,u,y,ev⟩

theorem Label.before (w : Label B e a) (pad : TieBookWrapper.Padded I A)
    (small : ∃ p q, Rim.Nested B.left.toFinset B.right.toFinset p q) (stable : NoNew A B) :
    ∃ u ∈ (initialBridges A.left A.right).1, Label A u a := by
  obtain ⟨d,_,_,b,ev⟩ := w.event
  obtain ⟨p,q,n⟩ := small
  have proper : DisjointCoreCreate.Bridge.Proper (B.side d).toFinset
      (B.side (!d)).toFinset e.1 e.2 a b := by
    cases d
    · exact DisjointCoreCreate.Bridge.west n ev
    exact DisjointCoreCreate.Bridge.east n ev
  obtain ⟨u,v,k,au,vb,xa,xb,ya,yb,ord,_⟩ := proper
  obtain ⟨i,j,ik,jk,il,ir,jl,jr⟩ := DisjointCoreCreate.Bridge.equalities au vb xa xb ya yb
  have old : Adjacent (upperVertices (A.side d).toFinset) a u := by
    rw [←il,←ir];apply stable d i;rw [ik,←jk];exact j.inner
  have other : Adjacent (upperVertices (A.side (!d)).toFinset) v b := by
    have revert : ∀ d,
        ∀ i : EdgeEquality (B.side (!d)).toFinset (B.side d).toFinset ∅,
          i.point ∈ upperClosure (B.side d).toFinset →
          Adjacent (upperVertices (A.side (!d)).toFinset) i.l i.r := by
      intro d
      cases d <;> first | exact stable true | exact stable false
    rw [←jl,←jr];apply revert d j;rw [jk,←ik];exact i.inner
  obtain ⟨l,r,edge,ls,rt,la,br,_⟩ := transverse_sources old other xa xb ya yb ord
  refine ⟨(l,r),Start.Ticket.mixed pad edge ls rt,?_,d,ls,rt,b,
    .transverse _ _ k old other xa xb ya yb ord ⟨la.trans_lt xa.1,xb.2.trans_le br⟩⟩
  rw [Start.Ticket.sides] at edge
  exact edge
end Source

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

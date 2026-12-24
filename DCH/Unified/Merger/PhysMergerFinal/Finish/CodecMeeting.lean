module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecShape
import Mathlib.Tactic

/-! The two source edges still meet at the recorded crossing even if one or both hull contacts have moved. -/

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


open SpineCore.Init SpineCore.Init.Cross

theorem Preserved.meeting (fixed : Preserved o τ A B) {u : Joint A o.left.side}
    (desc : Describes τ o o.left.side u)
    {q : OwnerRec} (side : q.left.side = o.left.side)
    (left : q.leftSrc = o.leftSrc) (right : q.rightSrc = o.rightSrc)
    (can : q.canonical τ B)
    (small : ∃ a b, Rim.Nested B.left.toFinset B.right.toFinset a b) :
    u.e.point ∈ upperHull B.left.toFinset ∧ u.e.point ∈ upperHull B.right.toFinset ∧
      u.e.point.1 ∈ Ioo (q.left.eval τ).1 (q.right.eval τ).1 := by
  have west := fixed.left _ _ desc.left.symm u.e.edge
  have east := fixed.right _ _ desc.right.symm u.i.edge
  have proper := proper_of_owner can small
  rw [left,right,side,desc.left,desc.right] at proper
  obtain ⟨a,b,p,west',east',_,_,xl,xr,slope,span⟩ := proper
  have ea := (Prod.mk.inj (same_edge west' west (.inl rfl))).2
  have ib := (Prod.mk.inj (same_edge east' east (.inr rfl))).1
  subst a b
  have xe := Compare.on_line u.e.edge.2.2.1 u.e.along
  have xi := Compare.on_line u.i.edge.2.2.1 u.i.along
  have col := u.i.column
  rw [u.same] at xi col
  rw [same_abscissa slope xl xr xe xi] at span
  obtain ⟨j,k,ep,ip,_⟩ := DisjointCoreCreate.Bridge.equalities west east u.e.column col xe xi
  have a := j.front
  have b := k.front
  rw [ep] at a
  rw [ip] at b
  have aux (d : Bool) (z : Point) (s : z ∈ upperHull (Stu B d)) (t : z ∈ upperHull (Stu B (!d))) :
      z ∈ upperHull B.left.toFinset ∧ z ∈ upperHull B.right.toFinset := by
    cases d
    · exact ⟨s,t⟩
    exact ⟨t,s⟩
  obtain ⟨l,r⟩ := aux _ _ a b
  exact ⟨l,r,span⟩


def CarriesOwners (x : Data) (h g : Heap) :=
  ∀ o ∈ DisjointCoreFront.owners x, ∀ row, h.lookup o.addr = some row →
    ∃ k, g.lookup o.addr = some k ∧ k 6 = row 6 ∧ k 7 = row 7

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

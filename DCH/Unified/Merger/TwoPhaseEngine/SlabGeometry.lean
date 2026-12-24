module
public import DCH.Unified.Merger.TwoPhaseEngine.BandTurns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Second
open Set
variable {S T U : Finset Point} {H : Finset Shortcut} {l r : ℝ}
local notation "B" => SiteBand S T H
local notation "A" => UpperChain S
local notation "D" => UpperChain U

structure Geometry (S T U : Finset Point) (H : Finset Shortcut) (l r : ℝ) : Prop where
  roofSite : RoofSite S T U H l r
  cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)
  gp : GeneralPosition (S ∪ T : Finset Point)
  dis : Disjoint S T
  spans : ∀ x ∈ Icc l r, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x

theorem Geometry.normal_joint (g : Geometry S T U H l r) {a b : ℝ} (e : EdgeEquality S T H)
    (left : l ≤ a) (right : b ≤ r) (one : a < e.point.1) (two : e.point.1 < b)
    (low : ∀ x ∈ Icc a e.point.1, roof A x ≤ roof D x)
    (high : ∀ x ∈ Icc e.point.1 b, roof A x ≤ roof D x) : False := by
  obtain ⟨s,t⟩ := g.spans e.point.1 ⟨left.trans one.le,two.le.trans right⟩
  apply no_interior_meeting g.gp g.dis (lo:=a) (hi:=b) _ ⟨one,two⟩ s t e.front
    ((front_unchanged g.cuts e.inner).mp e.facing)
  intro x xx
  have le : roof A x ≤ roof D x := (le_total x e.point.1).elim
    (fun u => low x ⟨xx.1,u⟩) (fun u => high x ⟨u,xx.2⟩)
  have mem : (x,roof A x) ∈ upperClosure U := closure_iff_roof.mpr
    ⟨g.roofSite.span ⟨left.trans xx.1,xx.2.trans right⟩,le⟩
  rw [g.roofSite.clipped] at mem
  exact (closure_iff_roof.mp (mem_clippedRegion.mp mem).1).2

theorem Geometry.reverse_joint (g : Geometry S T U H l r) {a b : ℝ} (e : EdgeEquality S T H)
    (left : l ≤ a) (right : b ≤ r) (one : a < e.point.1) (two : e.point.1 < b)
    (low : ∀ x ∈ Ioo a e.point.1, roof D x < roof A x)
    (high : ∀ x ∈ Ioo e.point.1 b, roof D x < roof A x) : False := by
  have gp : GeneralPosition (T ∪ S : Finset Point) := by rw [Finset.union_comm];exact g.gp
  obtain ⟨s,t⟩ := g.spans e.point.1 ⟨left.trans one.le,two.le.trans right⟩
  obtain ⟨u,au,ue⟩ := exists_between one
  obtain ⟨v,ev,vb⟩ := exists_between two
  have face := (front_unchanged g.cuts e.inner).mp e.facing
  apply no_interior_meeting gp g.dis.symm (lo:=u) (hi:=v) _ ⟨ue,ev⟩ t s face e.front
  intro x xx
  have before := au.trans_le xx.1
  have after := xx.2.trans_lt vb
  have dom : x ∈ Icc l r := ⟨left.trans before.le,after.le.trans right⟩
  by_cases eq : x = e.point.1
  · rw [eq,←e.height]
    exact le_of_not_gt fun h => face.2 (interior_iff_roof.mpr ⟨t,h⟩)
  have above := (lt_or_gt_of_ne eq).elim (fun h => low x ⟨before,h⟩) (fun h => high x ⟨h,after⟩)
  apply le_of_not_gt
  intro gt
  have ma : (x,roof A x) ∈ upperClosure S := closure_iff_roof.mpr ⟨g.roofSite.innerSpan x dom,le_rfl⟩
  have mt : (x,roof A x) ∈ upperClosure T := closure_iff_roof.mpr
    ⟨by
      obtain ⟨⟨p,hp,d⟩,q,hq,f⟩ := (g.spans x dom).2
      exact ⟨⟨p,hp,d.le⟩,q,hq,f.le⟩,gt.le⟩
  have yes := (clipped_classification g.cuts ma).1.mpr mt
  rw [←g.roofSite.clipped] at yes
  exact above.not_ge (closure_iff_roof.mp yes).2

end Second

end DCH.Unified.Merger.TwoPhaseEngine

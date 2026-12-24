module

public import DCH.Merger.AlignedArray
import Mathlib.Tactic

/-! Carry aligned array ranges through the actual recursion. Each selected
pivot splits its current range once. Each inversion splits first at the
pivot, then at the first and last computed equalities. Kept subarrays are
disjoint slices of the same backing store. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay

variable {S T U : Finset Point} {H : Finset Shortcut} {L : List Point}
local notation "Event" => PhaseEvent S T H

/-- The location of each comparison window, in left-to-right event order.
Its array descriptors are concrete handles obtained from its parent's cut. -/
structure EventViews (L : List Point) where
  lo : ℝ
  x : ℝ
  hi : ℝ
  left : AlignedArray L lo x
  right : AlignedArray L x hi

def Overlay.AlignedArray.Cut.views {l x r : ℝ} (c : AlignedArray.Cut L l x r) : EventViews L :=
  ⟨l,x,r,c.left,c.right⟩

inductive ArraySubdivision (sort : L.Pairwise fun a b => a.1 < b.1) :
    {lo hi : ℝ} → AlignedArray L lo hi → List Event → List (EventViews L) → ℕ → ℕ → Prop
  | stop (s : AlignedArray L lo hi) : ArraySubdivision sort s [] [] 0 s.credit
  | selected (s : AlignedArray L lo hi) (v : SiteInput S) (c : PointCertificate S T H)
      (same : c.origin=v.p) (inSite : v.p.1 ∈ Icc lo hi)
      (left : ArraySubdivision sort (s.split sort _ inSite).left F A m a)
      (right : ArraySubdivision sort (s.split sort _ inSite).right G B n b) :
      ArraySubdivision sort s (F ++ .selected lo hi v c :: G) (A ++ (s.split sort _ inSite).views :: B)
        ((s.split sort _ inSite).work+m+n) (a+b)
  | inverted (s : AlignedArray L lo hi) (v : SiteInput S) (e f : EdgeEquality S T H)
      (inSite : v.p.1 ∈ Icc lo hi) (first : e.point.1 ∈ Icc lo v.p.1) (last : f.point.1 ∈ Icc v.p.1 hi)
      (left : ArraySubdivision sort (((s.split sort _ inSite).left).split sort _ first).left F A m a)
      (right : ArraySubdivision sort (((s.split sort _ inSite).right).split sort _ last).right G B n b) :
      ArraySubdivision sort s (F ++ .inverted lo hi v e f :: G) (A ++ (s.split sort _ inSite).views :: B)
        ((s.split sort _ inSite).work+((s.split sort _ inSite).left.split sort _ first).work+
          ((s.split sort _ inSite).right.split sort _ last).work+m+n)
        (a+b+((s.split sort _ inSite).left.split sort _ first).right.credit+
          ((s.split sort _ inSite).right.split sort _ last).left.credit)

theorem Subdivision.locate {lo hi : ℝ} {events : List Event} (plan : Subdivision S T H lo hi events)
    (sort : L.Pairwise fun a b => a.1 < b.1) (s : AlignedArray L lo hi) :
    ∃ views work remaining, ArraySubdivision sort s events views work remaining := by
  induction plan with
  | stop => exact ⟨_,_,_,.stop s⟩
  | selected lo hi v c eq inSite _ _ ih₁ ih₂ =>
    let h := Ioo_subset_Icc_self inSite
    have col := congrArg Prod.fst eq
    rw [col] at ih₁ ih₂
    obtain ⟨_,_,_,l⟩ := ih₁ (s.split sort _ h).left
    obtain ⟨_,_,_,r⟩ := ih₂ (s.split sort _ h).right
    exact ⟨_,_,_,.selected s v c eq h l r⟩
  | inverted lo hi v e f a b _ _ ih₁ ih₂ =>
    have h : v.p.1 ∈ Icc lo hi := ⟨a.1.trans a.2.le,b.1.le.trans b.2⟩
    have l : e.point.1 ∈ Icc lo v.p.1 := ⟨a.1,a.2.le⟩
    have r : f.point.1 ∈ Icc v.p.1 hi := ⟨b.1.le,b.2⟩
    let z := s.split sort _ h
    obtain ⟨_,_,_,u⟩ := ih₁ (z.left.split sort _ l).left
    obtain ⟨_,_,_,w⟩ := ih₂ (z.right.split sort _ r).right
    exact ⟨_,_,_,.inverted s v e f h l r u w⟩

theorem ArraySubdivision.cost {sort : L.Pairwise fun a b => a.1 < b.1} {lo hi : ℝ} {s : AlignedArray L lo hi}
    {events : List Event} {views work remaining} (trace : ArraySubdivision sort s events views work remaining) :
    work+remaining ≤ s.credit+39*events.length := by
  induction trace with
  | stop => simp
  | selected s _ _ _ h _ _ l r =>
    have cut := s.cut_cost sort h
    dsimp only at cut
    simp only [List.length_append,List.length_cons]
    omega
  | inverted s _ _ _ h a b _ _ l r =>
    let z := s.split sort _ h
    have cut := s.cut_cost sort h
    have f := z.left.cut_cost sort a
    have g := z.right.cut_cost sort b
    dsimp only [z] at cut f g
    simp only [List.length_append,List.length_cons]
    omega

def PhaseEvent.aColumn : Event → ℝ | .selected l _ _ _ | .inverted l _ _ _ _ => l

def PhaseEvent.bColumn : Event → ℝ | .selected _ r _ _ | .inverted _ r _ _ _ => r

def EventViews.Fits (s : EventViews L) (e : Event) := s.lo=e.aColumn ∧ s.x=e.pivot.p.1 ∧ s.hi=e.bColumn

theorem ArraySubdivision.each {sort : L.Pairwise fun a b => a.1 < b.1} {lo hi : ℝ} {s : AlignedArray L lo hi}
    {events : List Event} {views work remaining} (trace : ArraySubdivision sort s events views work remaining) :
    List.Forall₂ EventViews.Fits views events := by
  induction trace with
  | stop => exact .nil
  | selected _ _ _ _ _ _ _ l r => exact List.rel_append l (.cons ⟨rfl,rfl,rfl⟩ r)
  | inverted _ _ _ _ _ _ _ _ _ l r => exact List.rel_append l (.cons ⟨rfl,rfl,rfl⟩ r)

end DCH.Merger

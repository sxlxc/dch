module
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalRanges
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.History
open DCH.Merger Set Overlay Historical GuardIndex Seeding
open scoped Classical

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

variable {ps : List (HeldSegment T G table)} {qs : List (HeldSegment S K other)}
  {i : EdgeEquality S T G} {j : EdgeEquality T S K}

def Merged (ps : List (HeldSegment T G table)) (qs : List (HeldSegment S K other))
    (e f : X) : Prop :=
  ∃ runs work, ∃ (s : Sites table (.equality e) (.equality f)) (r : Opposite (K:=K) other s.bands),
    Weave ps qs runs work ∧ inside s=(records ps).map Record.active ∧ outside r=records qs

theorem merge (geo : Geometry S T G K) (lo : x.point=e.point) (hi : y.point=f.point)
    (ordered : e.point.1≤f.point.1) (a : Ranges ps e.point.1 f.point.1)
    (b : Ranges qs x.point.1 y.point.1) : Merged ps qs e f := by
  suffices ∀n, ps.length+qs.length≤n → Merged ps qs e f from this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing ps qs e x
  rename_i n ih
  intro bound
  have reverse : Geometry T S K G :=
    ⟨by rw [Finset.union_comm]; exact geo.gp,geo.dis.symm,geo.back,geo.front⟩
  rcases ordered.eq_or_lt with eq|width
  · have same : e=f := SiteEnd.equality.inj
      (SiteEnd.column_injective (a₁:=.equality e) (a₂:=.equality f) eq)
    subst f
    rw [lo,hi] at b
    rw [a.done geo,b.done reverse]
    exact ⟨[],2,.done _,.done,.done,rfl,rfl⟩
  let w : Strip e f x y := ⟨geo,lo,hi,width⟩
  obtain ⟨i,j,block,le,front|back⟩ := nextBand w
  · obtain ⟨r,tail,eq,p⟩ := a.take block.width le front
    subst ps
    have z := (below_of_band geo front).2
    have z' : Below S T x.point.1 j.point.1 := by rw [lo,block.hi]; exact z
    have q := b.skip reverse block.flip.width.le z'
    obtain ⟨runs,work,t,u,exec,forward,backward⟩ := ih (tail.length+qs.length) (by simp only [List.length_cons] at bound; omega) block.hi le p q le_rfl
    obtain ⟨s,v,one,two⟩ := Exchange.prepend r block.forward t u
    refine ⟨_,_,s,v,Weave.front (q.head (by change e.point.1<j.point.1; rw [block.hi]; exact block.width)) exec,
      ?_,two.trans backward⟩
    rw [one,forward]
    simp only [Seeding.records,List.flatMap_cons,List.map_append]
  · have le' : j.point.1≤y.point.1 := by rwa [block.hi,hi]
    obtain ⟨r,tail,eq,q⟩ := b.take block.flip.width le' back
    subst qs
    have z := (below_of_band reverse back).2
    have z' : Below T S e.point.1 i.point.1 := by rw [←lo,←block.hi]; exact z
    have p := a.skip geo block.width.le z'
    obtain ⟨runs,work,t,u,exec,forward,backward⟩ := ih (ps.length+tail.length) (by simp only [List.length_cons] at bound; omega) block.hi le p q le_rfl
    obtain ⟨s,v,one,two⟩ := Exchange.finish r lo.symm block.hi.symm block.flip.width
      (reverses block.flip z) t u
    refine ⟨_,_,s,v,Weave.back (p.head (by change x.point.1< i.point.1; rw [lo]; exact block.width)) exec,
      one.trans forward,?_⟩
    rw [two,backward]
    rfl

end DCH.Unified.Merger.DisjointCoreWindow.History

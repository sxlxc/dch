module

public import DCH.Merger.ExchangeExterior
import Mathlib.Tactic

/-! Preserve the two equality boundaries under an interior replacement,
including a change to either family of shortcuts. Any new crossing outside
the edit was already present on the same edge. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Exchange
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

variable {V : Finset Point} {H N : Finset Shortcut} {v : SpliceView} {l h : Point}

def Braced (a b : SiteEnd S T G) (K : Finset Shortcut) : Prop :=
  ∃ (e f : EdgeEquality S T G) (x y : EdgeEquality T S K),
    a=.equality e ∧ b=.equality f ∧ Strip e f x y ∧
    (∀ i : EdgeEquality S T G, i.point.1∈Icc a.point.1 b.point.1) ∧
    (∀ i : EdgeEquality T S K, i.point.1∈Icc a.point.1 b.point.1)

private theorem facing {z : Point} (edit : v.Valid V T) (outside : v.Outside z.1)
    (was : ∀ k∈G,k.Local (upperClosure S) (upperClosure V))
    (now : ∀ k∈H,k.Local (upperClosure S) (upperClosure T)) (mem : z∈upperClosure S) :
    z∈frontier (clippedRegion (upperClosure V) G) ↔
      z∈frontier (clippedRegion (upperClosure T) H) := by
  rw [front_unchanged was mem,front_unchanged now mem]
  simpa [clippedRegion,upperHull] using (edit.outside_clipped ∅ (p:=z) outside).2.2

private theorem boundary {a : SiteEnd S T H} {i : EdgeEquality S V G}
    {j : EdgeEquality V S K} (both : j.point=i.point) (same : a.point=i.point)
    (old : Geometry S V G K) (now : Geometry S T H N)
    (edit : v.Valid V T) (left : v.leftEnd=some l) (right : v.rightEnd=some h)
    (off : i.point.1<l.1 ∨ h.1 < i.point.1) :
    ∃ (i' : EdgeEquality S T H) (j' : EdgeEquality T S N), a=.equality i' ∧ j'.point=i'.point := by
  have ext : v.Outside i.point.1 := off.imp (fun lt => ⟨_,left,lt⟩) (fun lt => ⟨_,right,lt⟩)
  let e : EdgeEquality S T H := ⟨i.point,i.l,i.r,i.edge,i.along,i.column,
    (facing edit ext old.front now.front i.inner).mp i.facing⟩
  have at_ : a=.equality e := SiteEnd.column_injective (congrArg Prod.fst same)
  have adj : Adjacent (upperVertices T) j.l j.r := by
    rw [←both] at off
    rcases off with before|after
    · exact (ReverseWing.mk (rightSide:=false) edit left right).edge j before
    · exact (ReverseWing.mk (rightSide:=true) edit left right).edge j after
  have member := (edit.outside_closure (p:=j.point) (by rwa [both])).mp j.inner
  exact ⟨e,⟨j.point,j.l,j.r,adj,j.along,j.column,
    (front_unchanged now.back member).mpr ((front_unchanged old.back j.inner).mp j.facing)⟩,at_,both⟩

theorem Braced.renew {a b : SiteEnd S V G} {a' b' : SiteEnd S T H} (ready : Braced a b K)
    (now : Geometry S T H N) (edit : v.Valid V T) (left : v.leftEnd=some l) (right : v.rightEnd=some h)
    (lo : a'.point=a.point) (hi : b'.point=b.point)
    (first : a.point.1<l.1) (last : h.1<b.point.1) : Braced a' b' N := by
  obtain ⟨e,f,x,y,rfl,rfl,w,fw,bw⟩ := ready
  obtain ⟨i,m,eq,low⟩ := boundary w.lo lo w.toGeometry now edit left right (.inl first)
  obtain ⟨j,n,ne,high⟩ := boundary w.hi hi w.toGeometry now edit left right (.inr last)
  have width : a'.point.1<b'.point.1 := by rw [lo,hi]; exact w.width
  refine ⟨i,j,m,n,eq,ne,⟨now,low,high,by rw [eq,ne] at width; exact width⟩,?_⟩
  rw [lo,hi]
  have off (z : ℝ) (out : z∉Icc e.point.1 f.point.1) : z<l.1 ∨ h.1<z := by
    rcases lt_or_ge z e.point.1 with lt|ge
    · exact .inl (lt.trans first)
    · exact .inr (last.trans (lt_of_not_ge fun le => out ⟨ge,le⟩))
  constructor
  · intro k
    by_contra miss
    have ext : v.Outside k.point.1 :=
      (off _ miss).imp (fun lt => ⟨_,left,lt⟩) (fun lt => ⟨_,right,lt⟩)
    exact miss (fw ⟨k.point,k.l,k.r,k.edge,k.along,k.column,
      (facing edit ext w.front now.front k.inner).mpr k.facing⟩)
  · intro k
    by_contra miss
    exact miss (bw (older edit left right w.back now.back k (off _ miss)))

end Exchange

end DCH.Merger

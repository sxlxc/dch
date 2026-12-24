module

public import DCH.Merger.InitialReady
import Mathlib.Tactic

/-! Boundary condition on just the original two chains. It is
independent of the shortcut sweeps and splitter representation. -/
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

def Crossed (S T : Finset Point) :=
  ∃ (a b : EdgeEquality S T ∅) (c d : EdgeEquality T S ∅),
    c.point=a.point ∧ d.point=b.point ∧ a.point.1<b.point.1 ∧
    (∀ z : EdgeEquality S T ∅,z.point.1∈Icc a.point.1 b.point.1) ∧
    (∀ z : EdgeEquality T S ∅,z.point.1∈Icc a.point.1 b.point.1)

def uncut (i : X) (cuts : ∀ k∈G,k.Local (upperClosure S) (upperClosure T)) :
    EdgeEquality S T ∅ :=
  ⟨i.point,i.l,i.r,i.edge,i.along,i.column,
    by simpa only [clipped_empty_eq,upperHull] using (front_unchanged cuts i.inner).mp i.facing⟩

def install (i : EdgeEquality S T ∅) (cuts : ∀ k∈G,k.Local (upperClosure S) (upperClosure T)) : X :=
  ⟨i.point,i.l,i.r,i.edge,i.along,i.column,(front_unchanged cuts i.inner).mpr
    (by simpa only [clipped_empty_eq,upperHull] using i.facing)⟩

theorem Crossed.frame (c : Crossed S T) (geo : Geometry S T G K) :
    ∃ (e f : X) (x y : Y),Strip e f x y ∧
      (∀ z : X,z.point.1∈Icc e.point.1 f.point.1) ∧ (∀ z : Y,z.point.1∈Icc e.point.1 f.point.1) := by
  obtain ⟨a,b,u,v,l,r,lt,m,n⟩ := c
  exact ⟨install a geo.front,install b geo.front,install u geo.back,install v geo.back,
    ⟨geo,l,r,lt⟩,fun z => m (uncut z geo.front),fun z => n (uncut z geo.back)⟩

theorem toCrossed (w : Strip e f x y)
    (first : ∀ z : X,z.point.1∈Icc e.point.1 f.point.1)
    (second : ∀ z : Y,z.point.1∈Icc e.point.1 f.point.1) : Crossed S T :=
  ⟨uncut e w.front,uncut f w.front,uncut x w.back,uncut y w.back,w.lo,w.hi,w.width,
    fun z => first (install z w.front),fun z => second (install z w.back)⟩

end Seeding

end DCH.Merger

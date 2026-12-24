module

public import DCH.Merger.RimHidden
import Mathlib.Tactic

/-! A constant-size extension of both input chains. On each side
the three visible endpoints alternate in color. The fourth point is
an extreme vertex of the right input only. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex Seeding Exchange
open scoped Classical

namespace Rim
variable {S T : Finset Point} {l r p q x y : Point} {t : ℝ}

variable {a b c z u v : Point} {R : Finset Point}

variable {I J : Inputs} {d : Bool} {L : List Point}

structure Frame where
  inner : Ends
  gate : Ends
  outer : Ends
  hidden : Ends

namespace Frame
variable (f : Frame)

def first (S : Finset Point) := f.inner.add S
def middle (S : Finset Point) := f.gate.add (f.first S)
def outside (S : Finset Point) := f.outer.add (f.middle S)
def full (S : Finset Point) := f.hidden.add (f.outside S)
def west (S : Finset Point) := f.outer.add (f.first S)
def east (S : Finset Point) := f.hidden.add (f.gate.add S)
def left (ps : List Point) := f.outer.wrap (f.inner.wrap ps)
def right (ps : List Point) := f.hidden.wrap (f.gate.wrap ps)
def visible (ps : List Point) := f.outer.wrap (f.gate.wrap (f.inner.wrap ps))
def pad (I : Inputs) : Inputs := ⟨f.left I.left,f.right I.right⟩

structure Suitable (f : Frame) (R : Finset Point) : Prop where
  a : f.inner.Around R
  b : f.gate.Around (f.first R)
  c : f.outer.Around (f.middle R)
  d : f.hidden.Between f.outer (f.middle R)
  one : f.inner.Fit R
  two : f.gate.Fit (f.first R)
  three : f.outer.Fit (f.middle R)
  four : f.hidden.Fit (f.outside R)

theorem choose (R : Finset Point) : ∃f : Frame,f.Suitable R := by
  obtain ⟨a,x,h⟩ := Ends.outside R
  obtain ⟨b,y,i⟩ := Ends.outside (a.add R)
  obtain ⟨c,z,j⟩ := Ends.outside (b.add (a.add R))
  obtain ⟨d,w,k⟩ := Ends.middle i j
  exact ⟨⟨a,b,c,d⟩,h,i,j,k,x,y,z,w⟩

@[simp] theorem points (I : Inputs) : (f.pad I).points=f.full I.points := by
  ext z
  simp only [pad,Inputs.points,left,right,Ends.wrapped,Finset.mem_union,full,outside,middle,first,Ends.mem]
  tauto

theorem sides (I : Inputs) :
    (f.pad I).left.toFinset=f.west I.left.toFinset ∧
    (f.pad I).right.toFinset=f.east I.right.toFinset := by
  simp only [pad,left,right,Ends.wrapped,west,east,first,and_self]

theorem length (I : Inputs) : (f.pad I).left.length=I.left.length+4 ∧
    (f.pad I).right.length=I.right.length+4 := by
  simp [pad,left,right,Ends.wrap]

end Frame

end Rim

end DCH.Merger

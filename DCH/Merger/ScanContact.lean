module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.LocatedPayload
public import DCH.Merger.GapCut
import Mathlib.Tactic

/-! Recover a source edge from the clipped edge that stopped the
cursor. At its right endpoint use the right vertex's annotation. In
the open edge the left vertex is already in the same source interval. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Cslib.Algorithms.Lean
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {L M : List Point} {α β : Type}
local notation "A" => UpperChain S
local notation "D" => UpperChain U
local notation "Event" => PhaseEvent S T H
local notation "W" => sharpWindows S U

namespace Overlay

variable {q a b : Point} {e : Edge}

def Edge.sampleColumn (e : Edge) (x : ℝ) : ℝ := if x=e.r.1 then e.r.1 else e.l.1

private theorem strict_below {u v : ℝ → ℝ} {m k n j x y z : ℝ}
    (f : ∀ t,u t=m*t+k) (g : ∀ t,v t=n*t+j)
    (xy : x<y) (yz : y<z) (left : u x<v x) (right : u z≤v z) : u y<v y := by
  rw [f,g] at left right ⊢
  rcases le_total m n with sl|sl
  · nlinarith only [left,mul_nonneg (sub_nonneg.mpr sl) (sub_nonneg.mpr xy.le)]
  rcases sl.eq_or_lt with eq|lt
  · subst m;linarith
  nlinarith only [right,mul_pos (sub_pos.mpr lt) (sub_pos.mpr yz)]

theorem Edge.sample_mem (s : Adjacent (upperVertices T) a b)
    (col : q.1∈Ioo a.1 b.1) (height : q.2=edgeHeight a b q.1)
    (l : e.l∈upperClosure T) (r : e.r∈upperClosure T) (on_ : e.On q) :
    e.sampleColumn q.1∈Ico a.1 b.1 := by
  unfold sampleColumn
  split
  next eq => exact eq ▸ (show q.1∈Ico a.1 b.1 from ⟨col.1.le,col.2⟩)
  next ne =>
    have tail := lt_of_le_of_ne on_.1.2 ne
    refine ⟨?_,on_.1.1.trans_lt col.2⟩
    by_contra! far
    have left := upperVertex_strictly_above_chord s.1 l r far (col.1.trans tail)
    have atLeft : edgeHeight e.l e.r a.1<edgeHeight a b a.1 := by simpa [edgeHeight] using left
    have atRight : edgeHeight e.l e.r e.r.1≤edgeHeight a b e.r.1 := by
      have last := Edge.on_right (e:=e) (.inl (on_.1.1.trans_lt tail))
      exact last.2.symm.trans_le (upperEdge_support s _ r)
    have eq := on_.2.symm.trans height
    apply eq.not_lt
    apply strict_below (m:=edgeSlope e.l e.r) (k:=e.l.2-edgeSlope e.l e.r*e.l.1)
      (n:=edgeSlope a b) (j:=a.2-edgeSlope a b*a.1) _ _ col.1 tail atLeft atRight
    all_goals intro t;unfold edgeHeight;ring

theorem edgeAt_sample {i : ℕ} {hi : i<L.length} (sub : ∀p∈L,p∈upperClosure T)
    (s : Adjacent (upperVertices T) a b) (col : q.1∈Ioo a.1 b.1) (height : q.2=edgeHeight a b q.1)
    (on_ : (edgeAt L i hi).On q) : (edgeAt L i hi).sampleColumn q.1∈Ico a.1 b.1 :=
  Edge.sample_mem s col height (sub _ (List.getElem_mem _)) (sub _ (List.getElem_mem _)) on_

end Overlay

end DCH.Merger

module

public import DCH.Merger.SourceFaceSlots
public import DCH.Merger.CreateWindowAgree
import Mathlib.Tactic

/-! A shortcut strictly spanning the edit hides every source vertex in it. Otherwise a cutting point in the edit interval gives its handle. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay ApplyShortcuts Reestablish
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace SourceFace
variable {l r p q v : Point} {L R D : List Point} {x : ℝ}
local notation "B" => clippedRegion (upperClosure T) H

open CreateShortcuts
variable {old : List CutGuard} {g : CutGuard} {k : Shortcut} {edge : Point → Option CutGuard}

def Covered (T : Finset Point) (H : Finset Shortcut) (a b : ℝ) :=
  ∃p∈ClippedChain T H,p.1∈Icc a b

theorem tip (index : Extents T H old) (m : g∈old) (at_ : EndsAt g p) :
    p∈ClippedChain T H := by
  have cut := (index.members g.cut).mpr ⟨g,m,rfl⟩
  have dom := (g.cut.extent_survives cut index.separate).trans (index.geometry _ m)
  have support (p : Point) (h : p∈B) := (mem_clippedRegion.mp h).2 g.cut cut
  rcases at_ with rfl|rfl
  · exact extent_end support dom g.width (.inl rfl)
  · exact extent_end support dom g.width (.inr rfl)

theorem inside_cut (index : Extents T H old) (m : g∈old)
    (vert : p∈upperVertices T) (range_ : p.1∈Ioo g.lo g.hi) : g.cut.height p.1<p.2 :=
  SpliceView.above_intermediate g.cut (a:=facePoint g.cut g.lo) (b:=facePoint g.cut g.hi)
    range_.1 range_.2 (tip index m (.inl rfl)).1.1 (tip index m (.inr rfl)).1.1 vert le_rfl le_rfl

theorem gap (index : Extents T H old) (m : g∈old) (vert : p∈ClippedChain T H) :
    p.1∉Ioo g.lo g.hi := by
  intro r
  have k := (index.members g.cut).mpr ⟨g,m,rfl⟩
  have bound := (mem_clippedRegion.mp vert.1).2 g.cut k
  have high (u) (at_ : EndsAt g u) : u∈upperClosure (discretize T H) := by
    rw [discretize_exact];exact (tip index m at_).1
  have v : p∈upperVertices (discretize T H) := by rw [upperVertices,discretize_exact];exact vert
  exact (SpliceView.above_intermediate g.cut (a:=facePoint g.cut g.lo) (b:=facePoint g.cut g.hi)
    r.1 r.2 (high _ (.inl rfl)) (high _ (.inr rfl)) v le_rfl le_rfl).not_ge bound

theorem turn (index : Extents T H old) (m : g∈old)
    (cross : x∈Icc g.lo g.hi) (pos : x∈Icc a b) :
    (∃q∈ClippedChain T H,q.1∈Icc a b ∧ EndsAt g q) ∨ (g.lo<a ∧ b<g.hi) := by
  by_cases l : a≤g.lo
  · exact .inl ⟨_,tip index m (.inl rfl),⟨l,cross.1.trans pos.2⟩,.inl rfl⟩
  by_cases r : g.hi≤b
  · exact .inl ⟨_,tip index m (.inr rfl),⟨pos.1.trans cross.2,r⟩,.inr rfl⟩
  exact .inr ⟨lt_of_not_ge l,lt_of_not_ge r⟩

theorem touched (index : Extents T H old) (seen : Covered T H a b)
    (m : g∈old) (cross : x∈Icc g.lo g.hi) (pos : x∈Icc a b) :
    ∃q∈ClippedChain T H,q.1∈Icc a b ∧ EndsAt g q := by
  obtain ⟨q,vert,range_⟩ := seen
  exact (turn index m cross pos).resolve_right (fun h =>
    gap index m vert ⟨h.1.trans_le range_.1,range_.2.trans_lt h.2⟩)

end SourceFace

end DCH.Merger

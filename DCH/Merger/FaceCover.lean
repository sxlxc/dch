module

public import DCH.Merger.ClippedPieces
public import DCH.Merger.ShadowTest
import Mathlib.Tactic

/-! Every finite edge of the original chain is covered on the clipped upper
boundary by its surviving original face and the active shortcut faces. -/

@[expose] public section
noncomputable section
namespace DCH
open Set
open scoped Classical

namespace LineFace
variable {T : Finset Point} {H : Finset Shortcut} {m b : ℝ}

/-- A singleton contact can use the vertical incidence bound. -/
def piece : LineFace (clippedRegion (upperClosure T) H) m b →
    Option (OuterPiece (clippedRegion (upperClosure T) H))
  | .missing _ => none
  | .point x _ => some (.vertical (x,m*x+b))
  | .edge e _ _ _ => some (.edge e)

theorem covers (f : LineFace (clippedRegion (upperClosure T) H) m b) {p : Point}
    (hp : p ∈ clippedRegion (upperClosure T) H) (hg : p.2 = m*p.1+b) :
    ∃ k ∈ f.piece, p ∈ k.carrier := by
  have hx : p.1 ∈ lineDomain (clippedRegion (upperClosure T) H) m b := by
    change (p.1,m*p.1+b) ∈ clippedRegion (upperClosure T) H
    simpa only [← hg] using hp
  cases f with
  | missing e => rw [e] at hx; exact hx.elim
  | point x dom =>
    rw [dom] at hx
    have eq := mem_singleton_iff.mp hx
    exact ⟨_,rfl,eq,by rw [←eq]; exact hg.le⟩
  | edge e hm hb dom =>
    rw [dom] at hx
    have hs := (e.graph_mem (convex_clippedRegion (convex_upperClosure T) H) hx).1
    rw [hm,hb,← hg] at hs
    exact ⟨_,rfl,hs⟩

end LineFace

theorem Shortcut.height_as_affine (s : Shortcut) (x : ℝ) :
    s.height x = edgeSlope s.left s.right*x+(s.left.2-edgeSlope s.left s.right*s.left.1) := by
  dsimp [height]; ring

def retained {T : Finset Point} (H : Finset Shortcut) {a b : Point}
    (e : Adjacent (upperVertices T) a b) :
    LineFace (clippedRegion (upperClosure T) H) (edgeSlope a b) (a.2-edgeSlope a b*a.1) :=
  clippedLineFace _ _ _ _ (by
    intro p hp
    have he := upperEdge_support e p (mem_clippedRegion.mp hp).1
    dsimp [edgeHeight] at he
    linarith)

/-- The actual frontier height above this edge equals the minimum of its
original supporting line and all shortcut heights. The interior-column
hypothesis excludes the two unbounded vertical side rays. -/
theorem frontier_on_original_or_cut {T : Finset Point} {H : Finset Shortcut} {a b p : Point}
    (e : Adjacent (upperVertices T) a b) (hx : p.1 ∈ Icc a.1 b.1)
    (hf : p ∈ frontier (clippedRegion (upperClosure T) H))
    (column : ∃ q ∈ interior (clippedRegion (upperClosure T) H), q.1 = p.1) :
    p.2 = edgeHeight a b p.1 ∨ ∃ s ∈ H, p.2 = s.height p.1 := by
  let ys := insert (edgeHeight a b p.1) (H.image fun s => s.height p.1)
  have hn : ys.Nonempty := Finset.insert_nonempty ..
  let y := ys.min' hn
  have hm := ys.min'_mem hn
  have hle (w : ℝ) (hw : w ∈ ys) : y ≤ w := ys.min'_le _ hw
  have edge : edgeHeight a b p.1 ∈ ys := Finset.mem_insert_self ..
  have hy : (p.1,y) ∈ clippedRegion (upperClosure T) H := by
    refine mem_clippedRegion.mpr ⟨(mem_upperClosure_over_edge (p := (p.1,y)) e hx).mpr (hle _ edge),?_⟩
    intro s hs
    exact hle _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs))
  have htop := frontier_top_at_interior_abscissa hf column hy
  have hd : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
    (isClosed_iInter fun s => isClosed_iInter fun _ => s.halfplane_closed)
  have hp := mem_clippedRegion.mp (show p ∈ clippedRegion (upperClosure T) H from hd.closure_eq ▸ hf.1)
  change y ∈ insert (edgeHeight a b p.1) (H.image fun s => s.height p.1) at hm
  rcases Finset.mem_insert.mp hm with he | hit
  · exact Or.inl (le_antisymm (upperEdge_support e p hp.1) (he ▸ htop))
  · obtain ⟨s,hs,hh⟩ := Finset.mem_image.mp hit
    exact Or.inr ⟨s,hs,le_antisymm (hp.2 s hs) (hh ▸ htop)⟩

theorem cover_original_edge {T : Finset Point} {H : Finset Shortcut} {a b p : Point}
    (e : Adjacent (upperVertices T) a b) (hx : p.1 ∈ Icc a.1 b.1)
    (hf : p ∈ frontier (clippedRegion (upperClosure T) H))
    (column : ∃ q ∈ interior (clippedRegion (upperClosure T) H), q.1 = p.1) :
    (∃ k ∈ (retained H e).piece, p ∈ k.carrier) ∨
    ∃ s, ∃ hs : s ∈ H, p.1 ∈ s.extent (upperClosure T) ∧
      ∃ k ∈ (s.face (T := T) hs).piece, p ∈ k.carrier := by
  have hd : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
    (isClosed_iInter fun s => isClosed_iInter fun _ => s.halfplane_closed)
  have hp : p ∈ clippedRegion (upperClosure T) H := hd.closure_eq ▸ hf.1
  rcases frontier_on_original_or_cut e hx hf column with h | ⟨s,hs,h⟩
  · left
    apply (retained H e).covers hp
    dsimp [edgeHeight] at h
    linarith
  · right
    refine ⟨s,hs,?_,(s.face hs).covers hp (h.trans (s.height_as_affine _))⟩
    change (p.1,s.height p.1) ∈ upperClosure T
    rw [← h]
    exact (mem_clippedRegion.mp hp).1

end DCH

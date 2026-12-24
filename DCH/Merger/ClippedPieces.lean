module

public import DCH.Merger.UncutArc
import Mathlib.Tactic

/-! Construct the actual finite portions of supporting lines retained on a
clipped upper hull. Disjoint shortcut extents ensure the graph of every cut
survives all the other cuts. -/

@[expose] public section
noncomputable section
namespace DCH
open Set
open scoped Classical

def lineDomain (B : Set Point) (m b : ℝ) := {x : ℝ | (x,m*x+b) ∈ B}

theorem lineDomain_closed {B : Set Point} (h : IsClosed B) (m b : ℝ) :
    IsClosed (lineDomain B m b) := h.preimage (show Continuous (fun x : ℝ => (x,m*x+b)) by fun_prop)

theorem lineDomain_convex {B : Set Point} (h : Convex ℝ B) (m b : ℝ) :
    Convex ℝ (lineDomain B m b) := by
  intro x hx y hy a c ha hc hac
  have hm := h hx hy ha hc hac
  change (a*x+c*y,m*(a*x+c*y)+b) ∈ B
  convert hm using 1
  apply Prod.ext
  · rfl
  change m*(a*x+c*y)+b = a*(m*x+b)+c*(m*y+b)
  linear_combination -b*hac

/-- A cut may miss, touch at one point, or have a positive-length face.
The bounds of each nonempty face are actual members of the clipped region. -/
inductive LineFace (B : Set Point) (m b : ℝ) where
  | missing (h : lineDomain B m b = ∅)
  | point (x : ℝ) (h : lineDomain B m b = {x})
  | edge (e : SupportedEdge B) (slope : e.slope = m) (offset : e.intercept = b)
      (span : lineDomain B m b = Icc e.a.1 e.b.1)

def clippedLineFace (T : Finset Point) (H : Finset Shortcut) (m b : ℝ)
    (hs : ∀ p ∈ clippedRegion (upperClosure T) H, p.2 ≤ m*p.1+b) :
    LineFace (clippedRegion (upperClosure T) H) m b := by
  let B := clippedRegion (upperClosure T) H
  let X := lineDomain B m b
  by_cases empty : X = ∅
  · exact .missing empty
  have ne := Set.nonempty_iff_ne_empty.mpr empty
  let R := Classical.choose (outer_bounds T)
  have hR := Classical.choose_spec (outer_bounds T)
  have lo : BddBelow X := ⟨-R,fun x hx => (hR (x,m*x+b) ((mem_clippedRegion.mp hx).1)).1⟩
  have hi : BddAbove X := ⟨R,fun x hx => (hR (x,m*x+b) ((mem_clippedRegion.mp hx).1)).2.1⟩
  have cl : IsClosed B := (isClosed_upperClosure T).inter
    (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
  have xl := (lineDomain_closed cl m b).isLeast_csInf ne lo
  have xr := (lineDomain_closed cl m b).isGreatest_csSup ne hi
  have line := lineDomain_convex (convex_clippedRegion (convex_upperClosure T) H) m b
  have domain : X = Icc (sInf X) (sSup X) := by
    ext x
    exact ⟨fun hx => ⟨xl.2 hx,xr.2 hx⟩,fun hx => line.ordConnected.out xl.1 xr.1 hx⟩
  have ord := xl.2 xr.1
  change sInf X ≤ sSup X at ord
  by_cases width : sInf X = sSup X
  · exact .point (sInf X) (domain.trans (by rw [← width,Set.Icc_self]))
  · let e : SupportedEdge B := ⟨(sInf X,m*sInf X+b),(sSup X,m*sSup X+b),m,b,
        lt_of_le_of_ne ord width,xl.1,xr.1,rfl,rfl,hs⟩
    exact .edge e rfl rfl domain

/-- Every point of the shortcut's original active segment still belongs
to the region after all disjoint shortcuts have been applied. -/
theorem Shortcut.extent_survives {T : Finset Point} {H : Finset Shortcut} {s : Shortcut}
    (hs : s ∈ H) (hd : (H : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T))) :
    s.extent (clippedRegion (upperClosure T) H) = s.extent (upperClosure T) := by
  ext x
  refine ⟨fun hx => (mem_clippedRegion.mp hx).1,?_⟩
  intro hx
  refine mem_clippedRegion.mpr ⟨hx,?_⟩
  intro t ht
  by_cases he : s = t
  · subst t; exact le_rfl
  by_contra! lt
  have hm : x ∈ t.extent (upperClosure T) := by
    obtain ⟨u,hu,hw⟩ := hx
    exact ⟨u,lt.le.trans hu,hw⟩
  exact (Set.disjoint_left.mp (hd hs ht he)) hx hm

/-- Canonical missing, singleton, or supported-segment descriptor for an
individual shortcut. -/
def Shortcut.face {T : Finset Point} {H : Finset Shortcut} (s : Shortcut) (hs : s ∈ H) :
    LineFace (clippedRegion (upperClosure T) H) (edgeSlope s.left s.right)
      (s.left.2-edgeSlope s.left s.right*s.left.1) :=
  clippedLineFace _ _ _ _ (by
    intro p hp
    have := (mem_clippedRegion.mp hp).2 s hs
    unfold height at this
    linarith)

end DCH

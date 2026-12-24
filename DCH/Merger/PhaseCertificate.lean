module

public import DCH.Merger.RefinePhase
import Mathlib.Tactic

/-! Geometric postconditions of the ordinary phase-I recursion. Its normal
and inverted bands tile the requested site in order, and every open band
carries an inequality between the actual two roofs. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay

variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H
local notation "End" => SiteEnd S T H
local notation "A" => UpperChain S
local notation "D" => UpperChain U

namespace RoofSite

private theorem below_outer {lo hi} (model : RoofSite S T U H lo hi)
    {a b : Point} (af : a ∈ frontier (clippedRegion (upperClosure T) H))
    (bf : b ∈ frontier (clippedRegion (upperClosure T) H)) (width : a.1 < b.1)
    {x : ℝ} (inSpan : x ∈ Icc a.1 b.1) (roofBelow : roof A x ≤ edgeHeight a b x) : roof A x ≤ roof D x := by
  have mem {p : Point} (f : p ∈ frontier (clippedRegion (upperClosure T) H)) : p ∈ upperClosure U := by
    rw [←model.clipped] at f
    exact (isClosed_upperClosure U).closure_eq ▸ f.1
  have contained : ({a,b} : Set Point) ⊆ upperClosure U := by
    intro p hp
    rcases hp with eq|eq
    · exact eq ▸ mem af
    · exact (show p=b from eq) ▸ mem bf
  have m : (x,roof A x) ∈ upperClosure ({a,b} : Set Point) :=
    below_chord_mem (Set.mem_insert ..) (Set.mem_insert_of_mem _ rfl) width inSpan roofBelow
  exact (closure_iff_roof.mp (upperClosure_min contained m)).2

private theorem point_band {lo hi} (model : RoofSite S T U H lo hi) (c : C)
    {x : ℝ} (range : x ∈ Icc lo hi) (within : x ∈ Icc c.left.1 c.right.1) : roof A x ≤ roof D x := by
  rcases (within.1.trans within.2).eq_or_lt with flat | width
  · have eq : c.origin.1 = x := by
      have o₁ := c.origin_mem.1
      have o₂ := c.origin_mem.2
      exact (o₂.trans (flat ▸ within.1)).antisymm (within.2.trans (flat ▸ o₁))
    rw [←eq]
    exact model.endpoint_height (.selected c) (eq ▸ range)
  · have inner : (x,roof A x) ∈ upperClosure S := closure_iff_roof.mpr ⟨model.innerSpan x range,le_rfl⟩
    exact model.below_outer c.leftExit c.rightExit width within
      (chordInCertificateSlab (.point c) inner width within)

theorem normal_polarity {p q : End} (model : RoofSite S T U H p.point.1 q.point.1)
    (cert : SlabWitness S T H p.toRight q.toLeft) {x : ℝ} (within : x ∈ Icc p.point.1 q.point.1) :
    roof A x ≤ roof D x := by
  by_cases left : x ≤ p.toRight.1
  · cases p with
    | selected c => exact model.point_band c within ⟨c.origin_mem.1.trans within.1,left⟩
    | equality e =>
      have eq : e.point.1 = x := within.1.antisymm left
      rw [←eq]
      exact model.endpoint_height (.equality e) (eq ▸ within)
  by_cases right : q.toLeft.1 ≤ x
  · cases q with
    | selected c => exact model.point_band c within ⟨right,within.2.trans c.origin_mem.2⟩
    | equality e =>
      have eq : e.point.1 = x := right.antisymm within.2
      rw [←eq]
      exact model.endpoint_height (.equality e) (eq ▸ within)
  have between := And.intro (lt_of_not_ge left) (lt_of_not_ge right)
  have inner : (x,roof A x) ∈ upperClosure S := closure_iff_roof.mpr ⟨model.innerSpan x within,le_rfl⟩
  have a : p.toRight ∈ frontier (clippedRegion (upperClosure T) H) := by
    cases p with | selected c => exact c.rightExit | equality e => exact e.facing
  have b : q.toLeft ∈ frontier (clippedRegion (upperClosure T) H) := by
    cases q with | selected c => exact c.leftExit | equality e => exact e.facing
  exact model.below_outer a b (between.1.trans between.2) ⟨between.1.le,between.2.le⟩
    (chordInCertificateSlab cert inner (between.1.trans between.2) ⟨between.1.le,between.2.le⟩)

end RoofSite

namespace Band

def lo : Band S T H → ℝ
  | .normal p _ => p.point.1
  | .inverted e _ => e.point.1

def hi : Band S T H → ℝ
  | .normal _ q => q.point.1
  | .inverted _ f => f.point.1

def Sound (U : Finset Point) : Band S T H → Prop
  | .normal p q => Nonempty (SlabWitness S T H p.toRight q.toLeft) ∧
      ∀ x ∈ Icc p.point.1 q.point.1, roof (UpperChain S) x ≤ roof (UpperChain U) x
  | .inverted e f => ∀ x ∈ Ioo e.point.1 f.point.1, roof (UpperChain U) x < roof (UpperChain S) x

def Tiles (l r : ℝ) : List (Band S T H) → Prop
  | [] => l = r
  | b::bs => l = b.lo ∧ b.lo < b.hi ∧ Tiles b.hi r bs

theorem Tiles.append {l m r : ℝ} {a b : List (Band S T H)} (ha : Tiles l m a) (hb : Tiles m r b) :
    Tiles l r (a++b) := by
  induction a generalizing l with
  | nil => exact (show l=m from ha) ▸ hb
  | cons z zs ih => exact ⟨ha.1,ha.2.1,ih ha.2.2⟩

end Band

theorem PhaseRun.certificate {W : EdgeWindows S U} {read : ℝ → SiteInput S} {p q : End} {xs s bands calls}
    (h : PhaseRun read W p q xs s bands calls) (model : RoofSite S T U H p.point.1 q.point.1) :
    Band.Tiles p.point.1 q.point.1 bands ∧ ∀ b ∈ bands, b.Sound U := by
  induction h with
  | zero same => exact ⟨same,by simp⟩
  | suspend _ _ _ _ _ ord gap =>
    refine ⟨⟨rfl,ord.1,rfl⟩,?_⟩
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨gap,fun _ hx => model.normal_polarity gap.some hx⟩
  | select ch c _ sepL sepR _ _ ia ib =>
    obtain ⟨tilesA,okA⟩ := ia (model.restrict le_rfl sepR.1.le)
    obtain ⟨tilesB,okB⟩ := ib (model.restrict sepL.1.le le_rfl)
    exact ⟨tilesA.append tilesB,fun b h => (List.mem_append.mp h).elim (okA b) (okB b)⟩
  | invert ch e f found _ _ ia ib =>
    obtain ⟨tilesA,okA⟩ := ia (model.restrict le_rfl (found.left.2.trans ch.cut.interior.2).le)
    obtain ⟨tilesB,okB⟩ := ib (model.restrict (ch.cut.interior.1.trans found.right.1).le le_rfl)
    refine ⟨tilesA.append ⟨rfl,found.left.2.trans found.right.1,tilesB⟩,?_⟩
    intro b hb
    rcases List.mem_append.mp hb with ha | rest
    · exact okA _ ha
    rcases List.mem_cons.mp rest with rfl|other
    · exact found.polarity
    · exact okB _ other

end DCH.Merger

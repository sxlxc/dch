module

public import DCH.Merger.MarkerDensity
public import DCH.Merger.ExteriorCuts
import Mathlib.Tactic

/-! Convert the paper's geometric rule on four consecutive segments of
a locally outer streak into the column bound used by directional scans. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SpliceView
open Set Overlay
variable {S : Finset Point} {H : Finset Shortcut} {E : Finset Point} {A : Set ℝ}

/-- A witness belongs to one of the four actual segments in the ordered,
clipped upper chain. The test is restricted to the stated polarity. -/
def FourSegments (L : List Point) (E : Finset Point) (A : Set ℝ) : Prop :=
  ∀ (i : ℕ) (hi : i+4<L.length), Icc (L[i]'(by omega)).1 L[i+4].1 ⊆ A →
    ∃ z∈E, ∃ (j : ℕ) (between : i ≤ j ∧ j < i + 4),
      z∈segment ℝ (L[j]'(by omega)) (L[j+1]'(by omega))

theorem FourSegments.spaced (four : FourSegments (UpperChain (discretize S H)) E A) : SpacedOn S H E A := by
  let L := UpperChain (discretize S H)
  have sort := upperChain_increasing (discretize S H)
  have index (v : Point) (h : v∈ClippedChain S H) : ∃ i, ∃ hi : i<L.length, L[i]=v :=
    List.mem_iff_getElem.mp (mem_upperChain.mpr (by simpa only [ClippedChain,upperVertices,discretize_exact] using h))
  have inc {i j : ℕ} (hi : i<L.length) (hj : j<L.length) (less : L[i].1<L[j].1) : i<j := by
    by_contra! rev
    rcases rev.eq_or_lt with rfl|lt
    · exact less.false
    · exact less.asymm (sort.rel_getElem_of_lt hj hi lt)
  have weak {i j : ℕ} (hi : i<L.length) (hj : j<L.length) (le : i≤j) : L[i].1≤L[j].1 := by
    rcases le.eq_or_lt with rfl|lt
    · rfl
    · exact (sort.rel_getElem_of_lt hi hj lt).le
  intro a va b vb c vc d vd e ve ab bc cd de active _ _
  obtain ⟨i,hi,rfl⟩ := index a va
  obtain ⟨j,hj,rfl⟩ := index b vb
  obtain ⟨k,hk,rfl⟩ := index c vc
  obtain ⟨m,hm,rfl⟩ := index d vd
  obtain ⟨n,hn,rfl⟩ := index e ve
  have := inc hi hj ab
  have := inc hj hk bc
  have := inc hk hm cd
  have := inc hm hn de
  have bound : i+4≤n := by omega
  obtain ⟨x,member,t,⟨lo,up⟩,hit⟩ := four i (show i+4<L.length from bound.trans_lt hn) (fun z hz => active ⟨hz.1,hz.2.trans (weak (by omega) hn bound)⟩)
  have loc := Exterior.segment_column (weak (i:=t) (j:=t+1) (by omega) (by omega) (by omega)) hit
  exact ⟨x,member,(weak hi (by omega) lo).trans loc.1,loc.2.trans (weak (by omega) hn (by omega))⟩

end DCH.Merger.SpliceView

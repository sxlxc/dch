module

public import DCH.Merger.CreateForwardSpacing
public import DCH.Merger.CreateWindowSpacing
import Mathlib.Tactic

/-! Lift the locally installed geometry to the entire forward archive, including the marker density in untouched intervals. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

namespace Historical
variable {V : Finset Point} {K : Finset Shortcut} {oldTab : CandidateTable V}
  {i j t y : SiteEnd S V H} {l r' : Point} {v : SpliceView}
  {all_ : Sites tab t y} {part : all_.Local i j} {prior : Opposite (K:=K) oldTab all_.bands}
local notation "Old" => SiteEnd S V H

open CreateShortcuts
variable {after_ : Sites tab p q} {n : ℕ} {retained : Finset Shortcut}
local notation "a_" => Prod.fst (SiteEnd.toRight i)
local notation "b_" => Prod.fst (SiteEnd.toLeft j)
local notation "U" => discretize T H

variable {patch : ArchivePatch part after_ n}
local notation "pre_" => Prod.fst (SiteEnd.toRight (Expanded.low (ArchivePatch.old patch)))
local notation "post_" => Prod.fst (SiteEnd.toLeft (Expanded.high (ArchivePatch.old patch)))

variable {N : Finset Shortcut}
local notation "U'" => discretize T N
local notation "region_" => clippedRegion (upperClosure T) H
local notation "diff_" => Changes T retained N a_ b_

theorem FringeInput.zone_transfer (h : FringeInput part prior v l r' T)
    (eq : clippedRegion (upperClosure T) retained=region_) (same : diff_)
    {x : ℝ} (span_ : Spans (UpperChain U') x) (zone : x∈forwardZone S T N) :
    x∈forwardZone S T H := by
  let f := (x,roof (UpperChain S) x)
  have mem : f∈upperClosure U' := closure_iff_roof.mpr ⟨span_,zone⟩
  rw [discretize_exact] at mem
  have yes : f∈region_ := by
    by_cases inside : x∈Ioo a_ b_
    · obtain ⟨⟨a,ma,lo⟩,⟨b,mb,hi⟩⟩ := (h.domain x
        (Icc_subset_Icc (owner_before false i) (neg_le_neg_iff.mp (owner_before true j))
          (Ioo_subset_Icc_self inside))).1
      have inner : f∈upperClosure S :=
        closure_iff_roof.mpr ⟨⟨⟨_,ma,lo.le⟩,⟨_,mb,hi.le⟩⟩,le_rfl⟩
      have local_ (k : Shortcut) (mk : k∈H) := (h.cuts k mk).shrink (Subset.rfl : upperClosure S⊆_) h.shrink
      exact (clipped_classification local_ inner).1.mpr mem.1
    rw [←eq]
    exact same.symm.member inside mem
  rw [←discretize_exact] at yes
  exact (closure_iff_roof.mp yes).2

theorem FringeInput.entire (h : FringeInput part prior v l r' T) (bracket : patch.Brackets l r')
    (eq : clippedRegion (upperClosure T) retained=region_) (same : diff_)
    {l' mid right_ : List CutGuard} {o : Result × List CutGuard}
    (w : CreateShortcuts.Window a_ b_ l' mid right_)
    (built : Renewed (forwardZone S T H) patch.markers (patch.runGaps eq) l' mid right_ o)
    (family : N=wings l' right_ ∪ o.1.family) :
    SpliceView.SpacedOn T N after_.markerSet (forwardZone S T N) := by
  subst N
  intro u hu m hm y hy z hz e he um my yz ze domain left right
  have start : u∈upperClosure (discretize T (wings l' right_ ∪ o.1.family)) :=
    by rw [discretize_exact]; exact hu.1
  have stop : e∈upperClosure (discretize T (wings l' right_ ∪ o.1.family)) :=
    by rw [discretize_exact]; exact he.1
  have zone : Icc u.1 e.1⊆forwardZone S T H :=
    fun _ pos => h.zone_transfer eq same (span_between start stop pos) (domain pos)
  by_contra miss
  have off := built.no_overlap w ((h.forward_plan patch).retain eq) hu hm hy hz he um my yz ze zone
    (fun ⟨f,mf,between⟩ => miss ⟨f,patch.marked mf,between⟩)
  have vert {f : Point} (mem : f∈ClippedChain T (wings l' right_ ∪ o.1.family)) (pos : f.1∈Icc u.1 e.1) :
      f∈ClippedChain T H := by
    unfold ClippedChain
    rw [←eq]
    exact same.symm.vertex (off _ pos) mem
  have width := ((um.trans my).trans (yz.trans ze)).le
  exact miss (h.spaced_wings bracket (vert hu ⟨le_rfl,width⟩) (vert hm ⟨um.le,(my.trans (yz.trans ze)).le⟩)
    (vert hy ⟨(um.trans my).le,(yz.trans ze).le⟩) (vert hz ⟨((um.trans my).trans yz).le,ze.le⟩)
    (vert he ⟨width,le_rfl⟩) um my yz ze zone left right off)

end Historical

end DCH.Merger

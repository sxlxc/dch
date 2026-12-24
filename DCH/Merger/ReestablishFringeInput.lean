module

public import DCH.Merger.ReestablishMarginSource
public import DCH.Merger.ReestablishStitched
public import DCH.Merger.ReestablishFusedMargins
import Mathlib.Tactic

/-! Inputs shared by the inward cases of the second phase. The two
guards refer to the same old archive as the input marker-spacing and
search-potential invariants. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
local notation "Old" => SiteEnd S V G
local notation "C" => PointCertificate V S K

structure FringeInput {a b p q : Old} {all : Sites table a b} (s : all.Local p q)
    (prior : Opposite (K:=K) tab all.bands) (v : SpliceView) (l r : Point) (T : Finset Point) where
  edit : v.Valid V T
  left : v.leftEnd=some l
  right : v.rightEnd=some r
  low : l.1∈Icc a.point.1 b.point.1
  high : r.1∈Icc a.point.1 b.point.1
  first : Choice false all.certs all.equalities l.1 v.old.1 p
  last : Choice true all.certs all.equalities r.1 v.old.1 q
  oldGP : GeneralPosition (S∪V : Finset Point)
  oldDis : Disjoint S V
  gp : GeneralPosition (S∪T : Finset Point)
  dis : Disjoint S T
  cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)
  rev : ∀ h∈K, h.Local (upperClosure V) (upperClosure S)
  shrink : upperClosure T⊆upperClosure V
  domain : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x
  owners : SpliceView.AnchorOwners v
  owned : owners.Correct G
  separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V))
  apart : (all.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval
  spaced : SpliceView.SpacedOn V G (fields all.certs all.equalities) (forwardZone S V G)
  reverseApart : (prior.selections : Set C).PairwiseDisjoint PointCertificate.interval
  reverseSpaced : SpliceView.SpacedOn S K (fields prior.selections prior.crossings) (reverseZone S V G)
  marks : Historical.ReverseMarks S V G (fields prior.selections prior.crossings)
  belongs : ∀ z∈fields prior.selections prior.crossings, z∈MarkerGap.selectedMarkers prior.selections ∨ ∃ e : EdgeEquality S V G, e.point=z

end DCH.Merger.Historical

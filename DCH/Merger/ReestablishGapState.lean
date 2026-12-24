module

public import DCH.Merger.JoinedBoundary
import Mathlib.Tactic

/-! A retained closed search keeps its rows, geometric coloring and
its proof that all keys are covered at the current two exits. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter
variable {S T : Finset Point} {G : Finset Shortcut}
local notation "C" => PointCertificate S T G

structure GapState (read : ℝ→SiteInput S) (p q : C) where
  keys : List ℝ
  splitter : Closed ℝ keys
  rows : SiteRows read p.origin q.origin keys
  colors : SiteBits read p q keys splitter.colors
  covered : ∀ i, ¬splitter.colors.Uncolored i
  tangent : Nonempty (TangentGap p q)

end DCH.Merger

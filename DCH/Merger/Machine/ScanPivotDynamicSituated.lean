module

public import DCH.Merger.Machine.ScanPivotDynamicBorders
public import DCH.Merger.Machine.ScanPivotDynamicEdgeTokens
public import DCH.Merger.Machine.ScanPivotDynamicResumedRows
public import DCH.Merger.Machine.ScanPivotDynamicExtensionTrees
public import DCH.Merger.Machine.ScanPivotDynamicRecovered
import Mathlib.Tactic

/-! The same reverse phase determines the retained subsequences and their intervening output. Both the deleted-window and retained-window equations are positional identities, valid also for repeated open margins. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical

namespace Gaps
open GuardIndex
variable {S T V : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
  {source : CandidateTable V} {dest : CandidateTable T} {lo hi : Point} {v : SpliceView}
  {a b p q : SiteEnd S V G} {hist : Sites table a b} {part : hist.Local p q}
  {old : Opposite (K:=K) source hist.bands}
  {m n : HeldSegment S K source} {result next : List (HeldSegment S K dest)}
local notation "Segment" => HeldSegment S K source

open ReversePatch
variable {read : GuardAccess}
  {core : List (HeldSegment S K dest)} {amount : ℕ}
  {low high : Option Point} {tape : Tape}

theorem situated (fr : FringeInput part old v lo hi T)
    (cut : Ranked v p.point q.point old.blocks result next part.before.spans part.after.spans)
    (output : Spine.Output v read p.point q.point old.blocks low high core result amount tape) :
    ∃(u z : Option Segment) (xs mid ys : List Segment),
      old.blocks=xs++(u.toList++(mid++(z.toList++ys))) ∧
      (∀m∈xs,m.b.point.1≤lo.1) ∧ (∀n∈ys,hi.1≤n.a.point.1) ∧
      Historical.Published xs ys result next ∧ Borders v lo hi read u z core result amount := by
  obtain ⟨u,z,l,r,body⟩ := borders fr output
  obtain ⟨xs,mid,ys,before,one,two,post⟩ := surround fr cut l r
  exact ⟨u,z,xs,mid,ys,before,one,two,post,body⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction

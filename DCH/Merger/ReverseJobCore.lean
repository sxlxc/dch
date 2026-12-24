module

public import DCH.Merger.ReverseJobBatch
public import DCH.Merger.Machine.ReversePacketRun
import Mathlib.Tactic

/-! Each closed phase-II interval uses the very same loaded cursor to start its shortcut window. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish CreateShortcuts Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace ReverseJobs

variable {V : Finset Point} {K : Finset Shortcut} {source : CandidateTable V} {tab : CandidateTable T}
  {p q r : SiteEnd T S K} {s : HeldSites tab p q} {n t time : ℕ} {x : ℝ}
  {v : SpliceView} {d : Bool}
local notation "R" => discretize S K
local notation "D" => UpperChain R
local notation "End" => SiteEnd T S K
local notation "Old" => SiteEnd V S K
local notation "Y" => EdgeEquality T S K
local notation "Y₀" => EdgeEquality V S K
local notation "C" => PointCertificate V S K
local notation "U" => PointCertificate T S K
local notation "Inv" => StoredBand T S K
local notation "Block" => HeldSegment S K tab
local notation "Prior" => HeldSegment S K source

variable {table : CandidateTable S} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {block : HeldSegment S K tab}
  {blocks : List (HeldSegment S K tab)} {js : List Job}

open Physical.PaperReplace.EqualityIndex

theorem core_jobs {fetch : ReadCross} {a b : ColumnArray (UpperChain T)} {ps}
    (run : ProcessCore K S tab fetch a ps b blocks time) :
    ∃js t,Batch blocks js t time ∧ Covered blocks js := by
  induction run with
  | done =>
    exact ⟨[],0,⟨.nil,by simp [total,visits]⟩,by simp [Covered]⟩
  | forward _ _ _ ih =>
    obtain ⟨js,t,batch,cover⟩ := ih
    exact ⟨js,t,batch.more (by omega),cover⟩
  | reverse l r a x y left right cur prev next b scan more ih =>
    obtain ⟨js,t,batch,cover⟩ := ih
    have one := Batch.one (whole b cur (congrArg Prod.fst scan.1)) (segment scan)
    exact ⟨_,_,(one.append batch).more (by omega),cover.cons cur (congrArg Prod.fst scan.1)⟩

end ReverseJobs

end DCH.Merger

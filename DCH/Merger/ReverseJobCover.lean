module

public import DCH.Merger.ReverseJobGaps
import Mathlib.Tactic

/-! The only untouched and unmarked strictly reversed columns are strictly outside the two old neighbors. This also handles a deleted vertex whose replacement list is empty. -/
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

variable {read : GuardAccess} {low high hit : Point} {was : List (HeldSegment S K source)}
  {stream : List (SiteBand S T H)} {core out rest : List (HeldSegment S K tab)}
  {l r' : Point} {f g : EdgeEquality S T H} {m k : HeldSegment S K source}
  {i j : PointCertificate V S K} {h z : PointCertificate T S K}
  {left right : EdgeEquality V S K} {e e' : EdgeEquality T S K}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
open ShortcutRuns (JumpTable)
variable {a₀ b₀ i₀ j₀ : SiteEnd S V H} {hist : Sites table a₀ b₀} {part : hist.Local i₀ j₀}
  {prior : Opposite (K:=K) source hist.bands} {count : ℕ} {patch : ArchivePatch part ss count}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}
  {old : List CutGuard} {edge : Fields} {links : CutGuard → ShortcutRuns.Links} {N : Finset Shortcut}

local notation "MR" => fields rev.selections rev.crossings
local notation "region" => reverseZone S T H
local notation "model_" => RoofSite S T (discretize T H) H (Prod.fst a₀.point) (Prod.fst b₀.point)
local notation "phaseModel" => RoofSite S T (discretize T H) H (Prod.fst i₀.point) (Prod.fst j₀.point)
local notation "low_" => i₀.point
local notation "high_" => j₀.point
local notation "X" => EdgeEquality S T H
variable {fr : FringeInput part prior v l r' T} {sweep : Sweep}

theorem Supplied.outside (yes : Supplied phase v prior tab js)
    (fr : FringeInput part prior v l r' T) (model : model_)
    (neg : x∈region) (off : Avoids js x) : v.Outside x := by
  obtain ⟨inner,windows⟩ := yes
  have localModel := model.restrict part.before.order part.after.order
  have clean := SiteBand.fuse_correct phase.tiling localModel
  have stuck : Icc i₀.point.1 x⊆region ∨ Icc x j₀.point.1⊆region := by
    by_cases before : x< i₀.point.1
    · exact .inl (fun _ h => (before.not_ge (h.1.trans h.2)).elim)
    by_cases after : j₀.point.1<x
    · exact .inr (fun _ h => (after.not_ge (h.1.trans h.2)).elim)
    exact open_gap clean inner windows.covered fr.width ⟨le_of_not_gt before,le_of_not_gt after⟩ neg off
  by_cases left : x<l.1
  · exact .inl ⟨l,fr.left,left⟩
  by_cases right : r'.1<x
  · exact .inr ⟨r',fr.right,right⟩
  exfalso
  rcases stuck with stuck|stuck
  · have on_ : l.1< i₀.point.1 := by
      rcases fr.first.location false with far|⟨e,eq,on_⟩
      · obtain ⟨lt,sign⟩ := fr.retained_left far model
        exact (sign.not_gt (stuck ⟨le_rfl,lt.le.trans (le_of_not_gt left)⟩)).elim
      · rw [eq];exact on_
    obtain ⟨m,_,key,j,_,limit,lt⟩ :=
      left_stop (windows.left (inward_left fr.left on_)) fr localModel clean.tiling (le_of_not_gt right) stuck off
    exact left (lt.trans_le (limit.extent fr key).1)
  · have on_ : j₀.point.1<r'.1 := by
      rcases fr.last.location true with far|⟨e,eq,on_⟩
      · obtain ⟨lt,sign⟩ := fr.retained_right (neg_le_neg_iff.mp far) model
        exact (sign.not_gt (stuck ⟨(le_of_not_gt right).trans lt.le,le_rfl⟩)).elim
      · rw [eq];exact neg_lt_neg_iff.mp on_
    obtain ⟨m,_,key,j,_,limit,lt⟩ :=
      right_stop (windows.right (inward_right fr.right on_)) fr localModel clean.tiling (le_of_not_gt left) stuck off
    exact right ((limit.extent fr key).1.trans_lt lt)

end ReverseJobs

end DCH.Merger

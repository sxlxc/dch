module

public import DCH.Merger.ReverseJobOwner
import Mathlib.Tactic

/-! Each old ray at an edited anchor is inside the interval charged to the inward guard on that side. The guard may have survived or been replaced by a virtual cut. -/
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

theorem left_anchor (yes : Supplied phase v prior tab js) (fr : FringeInput part prior v l r' T)
    (model : phaseModel) (mem : i∈prior.selections) (at_ : i.origin.1=l.1)
    (range : x∈Icc i.left.1 i.right.1) (off : Avoids js x) : False := by
  have neg := (hist.old_reverse (hist.selected_reverseAt prior ((prior.selection_iff _).mp mem))).2
  have on_ : l.1< i₀.point.1 := by
    have choice := fr.first
    generalize i₀=guard at choice ⊢
    cases choice with
    | outside near sign => exact (neg.not_ge (at_ ▸ sign)).elim
    | inside _ _ p => exact p.1
  obtain ⟨inner,windows⟩ := yes
  obtain ⟨m,mm,key,j,mj,bound,last⟩ := windows.left (inward_left fr.left on_)
  obtain ⟨_,before,reach⟩ := bound.extent fr key
  have lt : i.origin.1<m.b.point.1 := at_.trans_lt (on_.trans_eq (congrArg Prod.fst key.symm))
  have record := anchor_record mem mm ⟨before.trans_eq at_.symm,lt.le⟩
  have hi : i.right.1≤m.b.point.1 := le_of_not_gt fun bad =>
    m.b.outside_selected i ⟨i.origin_mem.1.trans_lt lt,bad⟩
  refine off _ mj ⟨(reach i record at_).trans range.1,
    range.2.trans (hi.trans ((congrArg Prod.fst key).trans_le ?_))⟩
  rcases last with ⟨e,hit,eq⟩|⟨k,_,edge,limit⟩
  · rw [eq]
    rcases hit with eq|cut
    · exact (congrArg Prod.fst eq).ge
    · exact (SiteBand.fuse_correct phase.tiling model).tiling.restrictions _ cut |>.2.2.1.le
  exact (fr.first.bound (fr.edit.old_left_link fr.left).2.2.1).le.trans
    ((fr.edit.old_right_link fr.right).2.2.1.le.trans (limit.extent fr edge).1)

theorem right_anchor (yes : Supplied phase v prior tab js) (fr : FringeInput part prior v l r' T)
    (model : phaseModel) (mem : i∈prior.selections) (at_ : i.origin.1=r'.1)
    (range : x∈Icc i.left.1 i.right.1) (off : Avoids js x) : False := by
  have neg := (hist.old_reverse (hist.selected_reverseAt prior ((prior.selection_iff _).mp mem))).2
  have on_ : j₀.point.1<r'.1 := by
    have choice := fr.last
    generalize j₀=guard at choice ⊢
    cases choice with
    | outside near sign => exact (neg.not_ge (at_ ▸ sign)).elim
    | inside _ _ p => exact neg_lt_neg_iff.mp p.1
  obtain ⟨inner,windows⟩ := yes
  obtain ⟨m,mm,key,j,mj,bound,first⟩ := windows.right (inward_right fr.right on_)
  obtain ⟨_,after,reach⟩ := bound.extent fr key
  have lt : m.a.point.1< i.origin.1 := (congrArg Prod.fst key).trans_lt (on_.trans_eq at_.symm)
  have record := anchor_record mem mm ⟨lt.le,at_.trans_le after⟩
  have lo : m.a.point.1≤ i.left.1 := le_of_not_gt fun bad =>
    m.a.outside_selected i ⟨bad,lt.trans_le i.origin_mem.2⟩
  refine off _ mj ⟨le_trans ?_ (lo.trans range.1),range.2.trans (reach i record at_)⟩
  rw [key]
  rcases first with ⟨e,hit,eq⟩|⟨k,_,edge,limit⟩
  · rw [eq]
    rcases hit with eq|cut
    · exact (congrArg Prod.fst eq).le
    · exact (SiteBand.fuse_correct phase.tiling model).tiling.restrictions _ cut |>.2.2.1.le
  exact (limit.extent fr edge).1.trans ((fr.edit.old_left_link fr.left).2.2.1.le.trans
    (neg_lt_neg_iff.mp (fr.last.bound (neg_lt_neg (fr.edit.old_right_link fr.right).2.2.1))).le)

end ReverseJobs

end DCH.Merger

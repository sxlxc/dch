module

public import DCH.Merger.ReverseJobCross
import Mathlib.Tactic

/-! Classify any strict reverse column missed by the closed-band jobs. It belongs to a continuous reverse interval touching one of the two guard columns. -/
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

theorem find_band {bs : List (SiteBand S T H)} (archive : Opposite (K:=K) tab bs)
    (hit : .reversed (.equality f) (.equality g)∈bs) :
    ∃b∈archive.blocks,b.a.point=f.point ∧ b.b.point=g.point := by
  induction archive with
  | done => cases hit
  | forward _ _ _ ih => exact ih ((List.mem_cons.mp hit).resolve_left (by simp))
  | reverse _ _ a b lo hi cells tail ih =>
    rcases List.mem_cons.mp hit with eq|mem
    · cases eq;exact ⟨_,List.mem_cons_self,lo,hi⟩
    · obtain ⟨m,mm,h⟩ := ih mem
      exact ⟨m,.tail _ mm,h⟩

theorem open_gap {a b : ℝ} (clean : SiteBand.Fused (discretize T H) a b stream)
    (archive : Opposite (K:=K) tab (stream.filter (fun b => !b.fringe)))
    (paid : Covered archive.blocks js) (width : a<b)
    (pos : x∈Icc a b) (neg : x∈region) (off : Avoids js x) :
    Icc a x⊆region ∨ Icc x b⊆region := by
  obtain ⟨band,mb,sound,_,_,range⟩ := clean.tiling.locate width pos
  cases band with
  | ordinary band =>
    cases band with
    | inverted e f => exact (clean.ordinary _ mb e f rfl).elim
    | normal => exact ((sound.2 x range).not_gt neg).elim
  | reversed i j =>
    obtain ⟨first,last⟩ := clean.ends _ mb
    cases i with
    | cut u =>
      have eq : u=a := first rfl
      subst u
      left
      intro y iy
      rcases eq_or_lt_of_le iy.1 with rfl|l
      · exact sound.1
      rcases eq_or_lt_of_le iy.2 with rfl|r
      · exact neg
      exact sound.2.2 _ ⟨l,r.trans_le range.2⟩
    | equality e =>
      cases j with
      | cut u =>
        have eq : u=b := last rfl
        subst u
        right
        intro y iy
        rcases eq_or_lt_of_le iy.2 with rfl|r
        · exact sound.2.1
        rcases eq_or_lt_of_le iy.1 with rfl|l
        · exact neg
        exact sound.2.2 _ ⟨range.1.trans_lt l,r⟩
      | equality f =>
        obtain ⟨band,mem,lo,hi⟩ := find_band (f:=e) (g:=f) archive (List.mem_filter.mpr ⟨mb,rfl⟩)
        obtain ⟨j,mj,first_,last_⟩ := paid _ mem
        exfalso
        apply off _ mj
        rw [first_,last_,lo,hi]
        exact range

end ReverseJobs

end DCH.Merger

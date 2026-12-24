module

public import DCH.Merger.ReverseJobCover
import Mathlib.Tactic

/-! A selected old anchor belongs to the unique reverse block spanning its column. Equality columns cannot be source vertices. -/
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

theorem disjoint_interiors (order : OrderedBlocks blocks) {a b : Block}
    (ma : a∈blocks) (mb : b∈blocks) (p : x∈Ioo a.a.point.1 a.b.point.1)
    (q : x∈Ioo b.a.point.1 b.b.point.1) : a=b := by
  induction blocks with
  | nil => cases ma
  | cons c tail ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp ma with rfl|m <;> rcases List.mem_cons.mp mb with rfl|n
    · rfl
    · exact (p.2.not_ge ((before _ n).trans q.1.le)).elim
    · exact (q.2.not_ge ((before _ m).trans p.1.le)).elim
    · exact ih rest m n

theorem selected_block {bs : List (SiteBand S V H)} {a : Opposite (K:=K) source bs}
    (mem : .selected i∈a.ends) : ∃b∈a.blocks,SiteEnd.selected i∈b.cells.ends := by
  induction a with
  | done => cases mem
  | forward _ _ _ ih => exact ih mem
  | reverse _ _ _ _ _ _ cells more ih =>
    simp only [Opposite.ends,Finset.mem_insert,reduceCtorEq,false_or,Finset.mem_union] at mem
    rcases mem with first|last
    · exact ⟨_,List.mem_cons_self,first⟩
    obtain ⟨b,mb,y⟩ := ih last
    exact ⟨b,.tail _ mb,y⟩

theorem anchor_record (mem : i∈prior.selections) (entry : m∈prior.blocks)
    (rng : i.origin.1∈Icc m.a.point.1 m.b.point.1) : SiteEnd.selected i∈m.cells.ends := by
  obtain ⟨b,mb,ms⟩ := selected_block ((prior.selection_iff _).mp mem)
  have pos := b.cells.record_range _ ms
  have strict (z : Prior) (h : i.origin.1∈Icc z.a.point.1 z.b.point.1) :
      i.origin.1∈Ioo z.a.point.1 z.b.point.1 :=
    ⟨lt_of_le_of_ne h.1 (z.a.no_vertex i.rays.vertex).symm,lt_of_le_of_ne h.2 (z.b.no_vertex i.rays.vertex)⟩
  have eq := disjoint_interiors (blocks_layout hist prior).1 mb entry (strict b pos) (strict m rng)
  exact eq ▸ ms

end ReverseJobs

end DCH.Merger

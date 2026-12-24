module

public import DCH.Merger.ReverseJobPass
import Mathlib.Tactic

/-! The scan across a moved crossing reaches the old outward ray. The stored neighboring site is strictly outside the edit and both of its ray endpoints are unchanged. -/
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

theorem exterior (fr : FringeInput part prior v l r' T) {a : Old} {b : End}
    (eq : b.point=a.point) (outside : a.point.1<l.1 ∨ r'.1<a.point.1) :
    b.toLeft=a.toLeft ∧ b.toRight=a.toRight := by
  obtain ⟨d,off⟩ : ∃d,ReverseWing.Before (l:=l) (r:=r') (d:=d) a.point.1 := by
    rcases outside with lt|gt
    · exact ⟨false,lt⟩
    · exact ⟨true,gt⟩
  let w : ReverseWing v V T l r' d := ⟨fr.edit,fr.left,fr.right⟩
  have unique : b=w.endpoint a off := SiteEnd.column_injective (congrArg Prod.fst (eq.trans (w.point _ off).symm))
  subst b
  cases a with
  | equality => exact ⟨rfl,rfl⟩
  | selected i => exact ⟨w.left_exit i off,w.right_exit i off⟩

theorem LeftLimit.extent (bound : LeftLimit (T:=T) m x) (fr : FringeInput part prior v l r' T)
    (key : m.b.point=low_) :
    x≤l.1 ∧ m.a.point.1≤l.1 ∧ ∀c : C, SiteEnd.selected c∈m.cells.ends → c.origin.1=l.1 → x≤c.left.1 := by
  obtain ⟨i,a,b,lt,maximum,ord,eq,rfl,far,_⟩ := bound
  have edge := fr.edit.old_left_link fr.left
  have before : i.origin.1<v.old.1 :=
    lt.trans ((congrArg Prod.fst key).trans_lt (fr.first.bound edge.2.2.1))
  have earlier : i.origin.1≤l.1 := le_of_not_gt fun inside =>
    before.not_ge (edge.2.2.2 i.origin i.rays.vertex inside)
  have out := (exterior fr eq (.inl (ord.1.trans_le earlier))).2
  rw [out]
  have reach : a.toRight.1≤ i.left.1 := a.exits_ordered _ ord
  refine ⟨reach.trans (i.origin_mem.1.trans earlier),far.trans earlier,?_⟩
  intro c cm at_
  have id : SiteEnd.selected c=.selected i := SiteEnd.column_injective
    (le_antisymm (maximum c cm) (earlier.trans_eq at_.symm))
  exact (SiteEnd.selected.inj id).symm ▸ reach

theorem RightLimit.extent (bound : RightLimit (T:=T) m x) (fr : FringeInput part prior v l r' T)
    (key : m.a.point=high_) :
    r'.1≤x ∧ r'.1≤m.b.point.1 ∧ ∀c : C, SiteEnd.selected c∈m.cells.ends → c.origin.1=r'.1 → c.right.1≤x := by
  obtain ⟨i,a,b,lt,minimum,ord,eq,rfl,far,_⟩ := bound
  have edge := fr.edit.old_right_link fr.right
  have later : v.old.1< i.origin.1 :=
    (neg_lt_neg_iff.mp (fr.last.bound (neg_lt_neg edge.2.2.1))).trans ((congrArg Prod.fst key.symm).trans_lt lt)
  have after : r'.1≤ i.origin.1 := edge.2.2.2 i.origin i.rays.vertex later
  have out := (exterior fr eq (.inr (after.trans_lt ord.1))).1
  rw [out]
  have reach : i.right.1≤a.toLeft.1 := (SiteEnd.selected i).exits_ordered _ ord
  refine ⟨after.trans (i.origin_mem.2.trans reach),after.trans far,?_⟩
  intro c cm at_
  have id : SiteEnd.selected c=.selected i := SiteEnd.column_injective
    (le_antisymm (at_.trans_le after) (minimum c cm))
  exact (SiteEnd.selected.inj id).symm ▸ reach

end ReverseJobs

end DCH.Merger

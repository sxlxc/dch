module

public import DCH.Merger.ReverseJobSupport
import Mathlib.Tactic

/-! At the extremes a former reverse band is still reversed after a vertical shrink. This supplies the endpoint crossing records that the strict interior crossing lemma does not cover. -/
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

theorem after_negative (fr : FringeInput part prior v l r' T)
    (_ss : Sites table u w) (pos : x∈Icc u.point.1 w.point.1) (neg : x∈reverseZone S V H) :
    x∈region := by
  let z : Point := (x,roof (UpperChain (discretize T H)) x)
  have mem : z∈upperClosure (discretize T H) :=
    closure_iff_roof.mpr ⟨span_between (endpoint_mem u) (endpoint_mem w) pos,le_rfl⟩
  rw [discretize_exact] at mem
  have older := clippedRegion_mono fr.shrink H mem
  rw [←discretize_exact] at older
  exact (closure_iff_roof.mp older).2.trans_lt neg

theorem guard_crossing (fr : FringeInput part prior v l r' T)
    (allMarks : ∀ e : EdgeEquality S V H, e.point∈fields prior.selections prior.crossings)
    (bracket : patch.Brackets l r') (low : u.point=a₀.point) (high : w.point=b₀.point)
    (e : X) (extreme : e.point.1≤u.point.1 ∨ w.point.1≤e.point.1) : e.point∈(MR) := by
  have out : v.Outside e.point.1 := by
    rcases extreme with left|right
    · exact .inl ⟨l,fr.left,left.trans_lt (patch.window.before.order.trans_lt bracket.1)⟩
    · exact .inr ⟨r',fr.right,(bracket.2.trans_le patch.window.after.order).trans_le right⟩
  let old : EdgeEquality S V H :=
    ⟨e.point,e.l,e.r,e.edge,e.along,e.column,(fr.edit.outside_clipped H out).2.2.mpr e.facing⟩
  have mem : e.point∈endMarks prior.ends := prior.marker_fields.symm ▸ allMarks old
  obtain ⟨a,b,lo,hi,width,pos,rev_⟩ := supported hist prior mem
  rw [←low] at lo
  rw [←high] at hi
  obtain ⟨z,az,zb⟩ := exists_between width
  have lower := lo.trans_lt az
  have upper := zb.trans_le hi
  have after {y : ℝ} (range : y∈Ioo a b) : y∈region :=
    after_negative fr ss (Ioo_subset_Icc_self (Ioo_subset_Ioo lo hi range)) (rev_ range)
  obtain ⟨m,n,first,last,mid,m₁,m₂⟩ := flanked ss rev ⟨lower.le,upper.le⟩ (after ⟨az,zb⟩)
  have clear (f : X) (inside : f.point.1∈Ioo a b) : False :=
    (f.height.symm.trans_le (closure_iff_roof.mp (endpoint_mem (.equality f))).2).not_gt (after inside)
  have same (f : X) (eq : e.point.1=f.point.1) (m : f.point∈(MR)) : e.point∈(MR) := by
    have id : SiteEnd.equality e=.equality f := SiteEnd.column_injective eq
    exact (SiteEnd.equality.inj id).symm ▸ m
  rcases extreme with left|right
  · refine same m (le_antisymm (left.trans first) ?_) m₁
    exact le_of_not_gt (fun lt => clear m ⟨pos.1.trans_lt lt,mid.1.trans zb⟩)
  · refine same n (le_antisymm ?_ (last.trans right)) m₂
    exact le_of_not_gt (fun lt => clear n ⟨az.trans mid.2,lt.trans_le pos.2⟩)

theorem crossings (fr : FringeInput part prior v l r' T)
    (allMarks : ∀ e : EdgeEquality S V H, e.point∈fields prior.selections prior.crossings)
    (bracket : patch.Brackets l r') (low : u.point=a₀.point) (high : w.point=b₀.point)
    (dom : ∀x∈Icc a₀.point.1 b₀.point.1,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (e : X) : e.point∈(MR) := by
  by_cases inside : e.point.1∈Ioo u.point.1 w.point.1
  · rw [←low,←high] at dom
    have cuts (k) (m : k∈H) := (fr.cuts _ m).shrink (Set.Subset.rfl : upperClosure S⊆_) fr.shrink
    have roof_ := RoofSite.on_domains fr.gp fr.dis cuts dom
    exact Finset.mem_union_right _ (ss.inner_crossing rev roof_ cuts fr.gp fr.dis dom e inside)
  exact guard_crossing fr allMarks bracket low high e <| or_iff_not_imp_left.mpr fun h =>
    le_of_not_gt fun lt => inside ⟨lt_of_not_ge h,lt⟩

/-- An equality outside the changed slab is also an old equality on
the same stationary edge. This only needs the old covered interval. -/
theorem crossing_range (fr : FringeInput part prior v l r' T)
    (bracket : patch.Brackets l r') (low : u.point=a₀.point) (high : w.point=b₀.point)
    (covered : ∀ e : EdgeEquality S V H, e.point.1∈Icc a₀.point.1 b₀.point.1)
    (e : X) : e.point.1∈Icc u.point.1 w.point.1 := by
  by_cases pos : e.point.1∈Icc u.point.1 w.point.1
  · exact pos
  have out : v.Outside e.point.1 := by
    rcases lt_or_ge e.point.1 u.point.1 with left|right
    · exact .inl ⟨l,fr.left,left.trans (patch.window.before.order.trans_lt bracket.1)⟩
    · have beyond : w.point.1<e.point.1 := lt_of_not_ge (fun h => pos ⟨right,h⟩)
      exact .inr ⟨r',fr.right,(bracket.2.trans_le patch.window.after.order).trans beyond⟩
  rw [low,high]
  exact covered ⟨e.point,e.l,e.r,e.edge,e.along,e.column,(fr.edit.outside_clipped H out).2.2.mpr e.facing⟩

end ReverseJobs

end DCH.Merger

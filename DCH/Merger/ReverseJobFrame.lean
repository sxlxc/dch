module

public import DCH.Merger.ReverseJobInherited
import Mathlib.Tactic

/-! Transfer the five-vertex spacing test to the untouched columns. An old equality cannot be strictly inside a reversed interval. An old selected marker is retained or belongs to a job. -/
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

theorem old_polarity (fr : FringeInput part prior v l r' T) (out : v.Outside x)
    (neg : x∈region) (pos : x∈Icc a₀.point.1 b₀.point.1) : x∈reverseZone S V H := by
  change roof (UpperChain (discretize V H)) x<roof (UpperChain S) x
  apply lt_of_not_ge
  intro le
  let z : Point := (x,roof (UpperChain S) x)
  have seen : z∈upperClosure (discretize V H) :=
    closure_iff_roof.mpr ⟨span_between (endpoint_mem a₀) (endpoint_mem b₀) pos,le⟩
  rw [discretize_exact] at seen
  have now : z∈upperClosure (discretize T H) := by
    rw [discretize_exact]
    exact (fr.edit.outside_clipped H out).1.mp seen
  exact (closure_iff_roof.mp now).2.not_gt neg

theorem Supplied.frame (yes : Supplied phase v prior tab js)
    (valid : ∀j∈js,j.Valid T S K (MR) region)
    (fr : FringeInput part prior v l r' T) (model : model_) (kept : Keeps prior rev)
    (low : u.point=a₀.point) (high : w.point=b₀.point) :
    SpliceView.SpacedOn S K (MR) (region ∩ {x | OffJobs js x}) := by
  intro a ha b hb c hc d hd e he ab bc cd de zone left right
  by_contra miss
  have away {x : ℝ} (pos : x∈Icc a.1 e.1) : Avoids js x :=
    avoids valid (zone pos).2 (fun ⟨_,m,eq⟩ => miss ⟨_,m,eq.symm ▸ pos⟩)
  have bounds : ∀z∈(MR),z.1∈Icc a₀.point.1 b₀.point.1 := by
    rw [←rev.marker_fields,←low,←high]
    exact (ss.reverse_schedule rev).bounded
  obtain ⟨g,mg,gx⟩ := left
  obtain ⟨h,mh,hx⟩ := right
  have extent := Icc_subset_Icc ((bounds _ mg).1.trans gx) (hx.trans (bounds _ mh).2)
  have oldZone : Icc a.1 e.1⊆reverseZone S V H := by
    intro x pos
    have neg := (zone pos).1
    exact old_polarity fr (yes.outside fr model neg (away pos)) neg (extent pos)
  have width := (ab.trans (bc.trans (cd.trans de))).le
  have lower : a.1∈Icc a.1 e.1 := ⟨le_rfl,width⟩
  have upper : e.1∈Icc a.1 e.1 := ⟨width,le_rfl⟩
  obtain ⟨i,ir,_,_,_,lo,_,firstSign⟩ := hist.negative (extent lower) (oldZone lower)
  obtain ⟨jl,j,_,_,_,hi,_,lastSign⟩ := hist.negative (extent upper) (oldZone upper)
  obtain ⟨z,mz,pz⟩ := fr.reverseSpaced a ha b hb c hc d hd e he ab bc cd de oldZone
    ⟨_,(fr.marks i ir (lo.1.trans lo.2) firstSign).1,lo.1.le⟩
    ⟨_,(fr.marks jl j (hi.1.trans hi.2) lastSign).2,hi.2.le⟩
  rcases fr.belongs _ mz with sel|⟨k,rfl⟩
  · exact miss ⟨z,Finset.mem_union_left _ (preserved yes fr
      (model.restrict part.before.order part.after.order) kept sel (away pz)),pz⟩
  have point := closure_iff_roof.mp (endpoint_mem (.equality k))
  exact (k.height.symm.trans_le point.2).not_gt (oldZone pz)

theorem Run.spacing (run : Run phase v prior rev blocks old edge links sweep N)
    (fr : FringeInput part prior v l r' T) (model : model_) (kept : Keeps prior rev)
    (low : u.point=a₀.point) (high : w.point=b₀.point) :
    SpliceView.SpacedOn S N (MR) region := by
  have valid := (run.queue.valid (Z:=region) run.sub).2
  exact run.installed.spacing valid (run.supplied.frame valid fr model kept low high)

end ReverseJobs

end DCH.Merger

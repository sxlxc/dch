module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreReuseHeights
import Mathlib.Tactic

/-! A descriptor classifies the same updated end as the two-phase pass. A strictly higher projection corresponds to a retained selected vertex, and a match to a retained equality. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

open Historical

variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "U" => discretize T G
local notation "D" => UpperChain (discretize T G)
local notation "W" => sharpWindows S (discretize T G)
local notation "IE" => InitialEnd S T (discretize T G) G
local notation "Band" => SiteBand S T G

def kind : IE → Word
  | .inverted .. => .scalar 0
  | .fixed (.equality _) => .scalar 1
  | .fixed (.selected _) => .scalar 2

theorem status_exact {lo hi} (model : RoofSite S T U G lo hi) {p : Old} (arr : ColumnArray D)
    (valid : arr.Valid p.point.1) (loc : p.point.1∈Set.Icc lo hi) (u : Updated T U G p) :
    status p.point (arr.vertical p.point.1)=kind u.current := by
  have on_ := arr.vertical_on (upperChain_increasing _) valid (model.span loc)
  have height := ((graph_roof (upperChain_increasing _) _).mp on_).2
  rw [arr.vertical_x] at height
  unfold status
  rw [height]
  cases u with
  | selected c f =>
    cases f with
    | inverted inv => simp only [SiteEnd.point,inv,↓reduceIte];rfl
    | retains b same =>
      have inside := b.inside
      rw [←model.clipped] at inside
      have less := (interior_iff_roof.mp inside).2
      simp only [SiteEnd.point,same,less,less.not_gt,↓reduceIte]
      rfl
  | lost e inv => simp only [SiteEnd.point,inv,↓reduceIte];rfl
  | equality e g same =>
    change e.point.1∈Set.Icc lo hi at loc
    rw [←same] at loc
    have level := model.frontier_height g.facing loc
    simp only [SiteEnd.point,←same,level.symm,lt_self_iff_false,↓reduceIte]
    rfl

inductive Issued (h : Storage) (loc : Point→ℕ) (node : Old→ℕ) (tab : CandidateTable S) :
    {p q : Old} → (s : Sites tab p q) → Updated T U G p → ColumnArray D → List Band →
      Finset ℕ → Word → Word → Word → Word → Prop
  | done (p : Old) (a : Updated T U G p) (arr : ColumnArray D) (base lo hi prev) :
      Issued h loc node tab (.done p) a arr [] base lo hi prev .nil
  | step {p q r : Old} {cell : Historical.Cell tab p q} {tail : Sites tab q r}
      {a : Updated T U G p} {b : Updated T U G q} {arr : ColumnArray D}
      {base lo hi prev next low high row front back}
      (start : AtRank D loc (arr.left q.point.1).keys.first lo hi)
      (stop : AtRank D loc (arr.left q.point.1).keys.past low high)
      (data : Descriptor h row prev low high (.ptr (node q)) (arr.vertical q.point.1))
      (fresh : data.id∉base)
      (test : read h data.id 8=some (kind b.current))
      (link : read h data.id 6=some next)
      (head : Historical.Step W cell a b front)
      (rest : Issued h loc node tab tail b (arr.right q.point.1) back (insert data.id base) low high row next) :
      Issued h loc node tab (.step cell tail) a arr (front++back) base lo hi prev row

theorem issued {p q : Old} {s : Sites table p q} {a : Updated T U G p} {arr bs}
    (pass : Historical.Pass W s a arr bs)
    (model : RoofSite S T U G p.point.1 q.point.1)
    (valid : ∀x∈Set.Icc p.point.1 q.point.1,arr.Valid x)
    {h loc base lo hi prev row} (node : Old→ℕ)
    (rows : Directed h loc base lo hi prev (s.records.map fun z => (node z,z.point))
      (arr.splitSites s.cuts).cuts row) :
    Issued h loc node table s a arr bs base lo hi prev row := by
  induction pass generalizing base lo hi prev row with
  | done p a arr =>
    simp only [Sites.records,List.map_nil] at rows
    cases rows
    exact .done ..
  | @step _ _ p q r cell tail arr a b _ head _ ih =>
    have range : q.point.1∈Set.Icc p.point.1 r.point.1 := ⟨cell.width.le,tail.order⟩
    have at_ := valid _ range
    have tag := status_exact model arr at_ range b
    have valid' (x) (m : x∈Set.Icc q.point.1 r.point.1) : (arr.right q.point.1).Valid x :=
      arr.valid_right at_ (valid x ⟨range.1.trans m.1,m.2⟩) m.1
    simp only [Sites.records,List.map_cons,Sites.cuts,ColumnArray.splitSites,ColumnArray.align_spec] at rows
    cases rows with
    | step l h data fresh test link rest =>
      rw [tag] at test
      exact .step l h data fresh test link head (ih (model.restrict range.1 le_rfl) valid' rest)

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

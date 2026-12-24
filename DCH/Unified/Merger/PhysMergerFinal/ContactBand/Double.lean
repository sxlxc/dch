module
public import DCH.Unified.Merger.PhysMergerFinal.ContactBand.Stationary
public import DCH.Unified.Merger.TwoPhaseEngine.CellHistory
import Mathlib.Tactic

/-! Contacts on both sides of an inverted stationary interval bound a strictly positive residual interval. The middle trace comes from the actual refinement job. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.ContactBand
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open Set OracleArray TreeSplitter Contact

variable {S V T U : Finset Point} {H K : Finset Shortcut} {back : Bool}
  {a b : InitialEnd S T U H} {e : EdgeEquality S T H} {F : List (SiteBand S T H)}


variable {τ : Params} {y z : SiteData}

variable {d : EdgeEquality S T H} {x : SiteData} {W : EdgeWindows S U}
  {s : Slice (SiteInput S)} {tree : TreeSplitter.Open ℝ} {read : ℝ → SiteInput S}

structure Double (a b : InitialEnd S T U H) (e d : EdgeEquality S T H)
    (τ : Params) (y x : SiteData) : Prop where
  left : Shifted false a b e τ y
  right : Shifted true (west false a e) b d τ x
  width : e.point.1 < d.point.1

def surround (a b : InitialEnd S T U H) (e d : EdgeEquality S T H)
    (F : List (SiteBand S T H)) :=
  piece false a b e :: (F ++ [piece true a b d])

theorem Double.build (one : Shifted false a b e τ y)
    (geom : Second.Geometry S T U H a.point.1 b.point.1)
    (lost : b.inversions = 1) (range : d.point.1 ∈ Ico a.point.1 b.point.1)
    (prior : Inward.Before false S T b.point.1 d.point.1) (ord : e.point.1 ≤ d.point.1)
    (shape : x.inner.map (Loc.eval τ) = Trim.band false S d.point.1 e.point.1) :
    Double a b e d τ y x := by
  have hit : Hit true (west false a e) b d :=
    of_before one.hit.restrict lost ⟨neg_lt_neg range.2,neg_le_neg ord⟩ prior
  refine ⟨one,⟨hit,shape⟩,ord.lt_of_ne ?_⟩
  intro same
  have high : ∀ u ∈ Ioc e.point.1 b.point.1, roof (UpperChain U) u < roof (UpperChain S) u := by
    rw [same];exact hit.strict
  exact geom.reverse_joint e le_rfl le_rfl one.hit.range.1 (same.trans_lt range.2)
    (fun _ h => one.hit.strict _ ⟨h.1.le,h.2⟩) (fun _ h => high _ ⟨h.1,h.2.le⟩)

theorem Double.slice (both : Double a b e d τ y x) (rows : SliceRows a.point b.point s) :
    y.inner.map (Loc.eval τ) = (trim false e s).items.map SiteInput.p ∧
    x.inner.map (Loc.eval τ) = (trim true d (trim false e s)).items.map SiteInput.p ∧
    SliceRows e.point d.point (trim true d (trim false e s)) :=
  ⟨both.left.slice rows,both.right.slice (both.left.hit.trim_rows rows),
    both.right.hit.trim_rows (both.left.hit.trim_rows rows)⟩

theorem Double.initial (both : Double a b e d τ y x)
    (rest : InitialRun W read (.fixed (.equality e)) (.fixed (.equality d))
      (reduce true d (reduce false e tree)) F) :
    InitialRun W read a b tree (surround a b e d F) :=
  both.left.hit.initial (both.right.hit.initial rest)

theorem Double.payload (both : Double a b e d τ y x)
    (rest : PayloadInitial W (.fixed (.equality e)) (.fixed (.equality d))
      (trim true d (trim false e s)) F) :
    PayloadInitial W a b s (surround a b e d F) :=
  both.left.hit.payload (both.right.hit.payload rest)

theorem Double.tiling (both : Double a b e d τ y x)
    (rest : SiteBand.Tiling U e.point.1 d.point.1 F) :
    SiteBand.Tiling U a.point.1 b.point.1 (surround a b e d F) :=
  both.left.hit.attach_tiles (both.right.hit.attach_tiles rest)

open Second (Fragments)

theorem Double.fragments (both : Double a b e d τ y x)
    {u : PayloadState S} {cells es}
    (trace : CellTrace W (.equality e) (.equality d) u cells es) :
    Fragments W a.point.1 b.point.1 (surround a b e d (CellTrace.bands cells)) es 3 := by
  have last : Fragments W d.point.1 b.point.1 [piece true a b d] [] 1 :=
    .reverse (.equality d) (.cut b.point.1) both.right.hit.sound both.right.hit.range.2 (.nil _)
  have middle := Fragments.normal trace both.width.le last
  rw [List.append_nil] at middle
  exact .reverse (.cut a.point.1) (.equality e) both.left.hit.sound both.left.hit.range.1 middle

end DCH.Unified.Merger.PhysMergerFinal.Start.ContactBand

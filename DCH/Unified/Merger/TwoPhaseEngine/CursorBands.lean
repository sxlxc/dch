module
public import DCH.Unified.Merger.TwoPhaseEngine.CursorLimit
import Mathlib.Tactic

/-! A stationary row retains its archived interval and its splitter
payload after opening. The two outward walks cover every such interval.
Classifying a boundary on the new roof may give an inversion. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Overlay Filter PhysMergerStep DisjointCoreTwoPhase ColumnRay Historical CutList
open scoped Classical

namespace Cursor

variable {S V : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {tab : CandidateTable S} {a d : SiteEnd S V H} {view : SpliceView}
  {hist : List (Bool × SiteData)} {z : SiteData}

theorem stationary_archive (sites : Sites tab a d)
    (aligned : sites.bands.Forall₂ (HistoricalRow τ view L) hist)
    (mem : z ∈ stream false hist) :
    ∃ (i j : SiteEnd S V H) (state : PayloadState S),
      a.point.1 ≤ i.point.1 ∧ i.Ordered j ∧ j.point.1 ≤ d.point.1 ∧
      z.lo.matches τ false i ∧ z.hi.matches τ true j ∧
      SliceRows i.point j.point state.rows ∧ z.inner.map (Loc.eval τ) = state.rows.items.map SiteInput.p ∧
      (StoredBand.normal i j state).Valid := by
  induction sites generalizing hist with
  | done => cases aligned; contradiction
  | @step a b d cell tail ih =>
    rw [Sites.bands] at aligned
    cases aligned with
    | @cons _ row _ rest head more =>
      obtain ⟨tag,w⟩ := row
      have later (hit : z ∈ stream false rest) :
          ∃ (i j : SiteEnd S V H) (state : PayloadState S),
            a.point.1 ≤ i.point.1 ∧ i.Ordered j ∧ j.point.1 ≤ d.point.1 ∧
            z.lo.matches τ false i ∧ z.hi.matches τ true j ∧
            SliceRows i.point j.point state.rows ∧
            z.inner.map (Loc.eval τ) = state.rows.items.map SiteInput.p ∧
            (StoredBand.normal i j state).Valid := by
        obtain ⟨i,j,state,lo,ok⟩ := ih more hit
        exact ⟨i,j,state,cell.width.le.trans lo,ok⟩
      cases tag
      · rcases List.mem_cons.mp (show z ∈ w :: stream false rest from mem) with rfl|hit
        · cases cell with
          | reverse => exact head.elim
          | forward _ _ arc =>
            exact ⟨a,b,arc.saved,le_rfl,arc.valid.2.1,tail.order,head.1,head.2.1,
              arc.valid.1,head.2.2.trans arc.valid.1.points.symm,arc.valid⟩
        exact later hit
      exact later mem

end Cursor

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f} {e : EngineInput τ scan}
  {v : Opening.Mem} {y : State} {hist : List (Bool × SiteData)}
  {m : ℕ} {gone : Finset ℕ} {z : SiteData}

local notation "S" => List.toFinset (Inputs.side (painted τ J G) (!b))
local notation "V" => List.toFinset (Inputs.side (painted τ I K) b)
local notation "T" => List.toFinset (Inputs.side (painted τ J G) b)
local notation "H" => Data.family (StageSource.x scan) τ b
local notation "U" => discretize T H

theorem OpenOrder.stationary_band (order : OpenOrder e v y hist m gone)
    (mem : z ∈ stream false hist) :
    ∃ i j : SiteEnd S V H,
      e.w.faces.p.point.1 ≤ i.point.1 ∧ i.Ordered j ∧ j.point.1 ≤ e.w.faces.q.point.1 ∧
      z.lo.matches τ false i ∧ z.hi.matches τ true j ∧
      z.inner.map (Loc.eval τ) = closedPart (UpperChain S) i.point.1 j.point.1 := by
  obtain ⟨i,j,_,lo,ord,hi,low,high,rows,eq,_⟩ :=
    Cursor.stationary_archive e.w.faces.part.live order.aligned mem
  exact ⟨i,j,lo,ord,hi,low,high,eq.trans rows.points⟩

theorem OpenOrder.stationary_current (order : OpenOrder e v y hist m gone)
    (mem : z ∈ stream false hist) {west east : Loc}
    (left : (west.eval τ).1 < e.w.faces.p.point.1)
    (right : e.w.faces.q.point.1 < (east.eval τ).1) :
    ∃ (i j : SiteEnd S V H) (state : PayloadState S),
      (west.eval τ).1 < i.point.1 ∧ i.Ordered j ∧ j.point.1 < (east.eval τ).1 ∧
      z.lo.matches τ false i ∧ z.hi.matches τ true j ∧
      SliceRows i.point j.point state.rows ∧ z.inner.map (Loc.eval τ) = state.rows.items.map SiteInput.p ∧
      (StoredBand.normal i j state).Valid ∧
      RoofSite S T U H i.point.1 j.point.1 ∧
      Nonempty (Updated T U H i) ∧ Nonempty (Updated T U H j) := by
  obtain ⟨i,j,state,lo,ord,hi,low,high,rows,eq,valid⟩ :=
    Cursor.stationary_archive e.w.faces.part.live order.aligned mem
  have roof : RoofSite S T U H i.point.1 j.point.1 :=
    (RoofSite.on_domains e.fr.gp e.fr.dis
      (G:=H) (fun k mk => (e.fr.cuts k mk).shrink Set.Subset.rfl e.fr.shrink)
      e.fr.domain).restrict lo hi
  have classify (a : SiteEnd S V H) (range : a.point.1 ∈ Set.Icc i.point.1 j.point.1) :
      Nonempty (Updated T U H a) := by
    obtain ⟨u,_⟩ := Updated.fresh a (storedColumns (UpperChain U) rfl) roof range
      (storedColumns_valid _ rfl _) (clippedRegion_mono e.fr.shrink H)
    exact ⟨u⟩
  exact ⟨i,j,state,left.trans_le lo,ord,hi.trans_lt right,low,high,rows,eq,valid,roof,
    classify i ⟨le_rfl,ord.1.le⟩,classify j ⟨ord.1.le,le_rfl⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine

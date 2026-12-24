module

public import DCH.Merger.ReverseRayRead
import Mathlib.Tactic

/-! Replace at a selected anchor. Read the outward neighbor through
one link. Scan its bounded interval, resume its stored search, and link
the new cells to the untouched side. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay OracleArray TreeSplitter Reestablish
open scoped Classical
variable {S V T E : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable T}
local notation "A" => ColumnArray (UpperChain T)
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd T S K
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K

local notation "N" => PointCertificate T S K
local notation "C" => PointCertificate V S K
local notation "Old" => SiteEnd V S K
local notation "R" => discretize S K
local notation "D" => UpperChain (discretize S K)
local notation "W" => sharpWindows T (discretize S K)
variable {source : CandidateTable V} {v : SpliceView} {d : Bool} {x lo hi : ℝ}
  {p q : SiteEnd T S K} {s : HeldSites tab p q} {work : ℕ} {es : List (PhaseEvent T S K)}

variable {a b : SiteEnd V S K} {cell : HeldCell source a b} {old : HeldSites source a b}

inductive ProcessAnchor (v : SpliceView) (d : Bool) (tab : CandidateTable T) :
    {a b : Old} → HeldCell source a b → (p q : End) → AlignedArray D p.point.1 q.point.1 →
    HeldSites tab p q → ℕ → Prop
  | numeric {a b cell p q full} (log : AnchorLog tab p q full)
      (src : NumericInput v d tab (source:=source) (a:=a) (b:=b) cell full log.query.start)
      {array time} (run : RefineOrdinary R p q log.query.start array log.bands time) :
      ProcessAnchor v d tab cell p q array log.ready time
  | resumed {a b read sep prev shape frame} (s : GapState read a b) {keys}
      {closed : SplitterJoin.Closed s.keys} (exact_ : s.splitter=.joined closed)
      {p q} (job : GapResume closed p q tab (ReverseWing.rebase (v:=v) (d:=d) tab prev)) (log : JoinedLog tab p q)
      {array time} (ran : JoinExecution closed p q job.read tab (ReverseWing.rebase (v:=v) (d:=d) tab prev) array log.ready log.work time) :
      ProcessAnchor v d tab (.joined a b read s sep prev shape frame keys) (.selected p) (.selected q) array log.ready time

theorem AnchorAction.process (action : AnchorAction v d tab cell p q s work es)
    (valid : EventList W p q es) (array : AlignedArray D p.point.1 q.point.1) :
    ∃time,ProcessAnchor v d tab cell p q array s time ∧
      time≤34*(work+(es.map (PhaseEvent.work W)).sum)+16+array.credit := by
  have minTests := measured_events W es valid.realized
  cases action with
  | numeric log src =>
    obtain ⟨t,run,paid⟩ := refine_ordinary log.produced.output (Reestablish.KeptPayloads.ordinary log.retained) valid.realized array
    exact ⟨t,.numeric log src run,by omega⟩
  | resumed state suspended job log ran =>
    obtain ⟨t,run,paid⟩ := ran.execute valid array
    exact ⟨t,.resumed state suspended job log run,by dsimp only [SiteEnd.point];omega⟩

def AnchorRead (v : SpliceView) (d : Bool) (finger : Cursor D x) (cell : HeldCell source a b)
    (s : HeldSites tab p q) (time : ℕ) : Prop :=
  ∃(array : AlignedArray D p.point.1 q.point.1) (setup steps : ℕ),
    ReadSite finger p q array setup ∧ ProcessAnchor v d tab cell p q array s steps ∧
      time=setup+steps+21

theorem AnchorAction.execute (action : AnchorAction v d tab cell p q s work es)
    (finger : Cursor D x) (pos : x∈Icc p.point.1 q.point.1)
    (bound : closedColumns D p.point.1 q.point.1≤16) (ordered : EventList W p q es)
    (model : RoofSite T S R K p.point.1 q.point.1) (width : p.point.1<q.point.1) :
    ∃time,AnchorRead v d finger cell s time ∧
      time≤34*(work+(es.map (PhaseEvent.work W)).sum)+466 := by
  obtain ⟨array,setup,built,bill⟩ := read_site finger pos s width model
  obtain ⟨steps,run,cost⟩ := action.process ordered array
  exact ⟨_,⟨array,setup,steps,built,run,rfl⟩,by omega⟩

inductive WingRead (v : SpliceView) {tab : CandidateTable V} {rows : CandidateTable T}
    (finger : Cursor D x) :
    Bool → {p q : Old} → HeldSites tab p q → {p' q' : End} → HeldSites rows p' q' → ℕ → Prop
  | left {p m q : Old} {p' m' q' : End}
      (head : HeldSites tab p m) (c : HeldCell tab m q)
      (front : HeldSites rows p' m') (result : HeldSites rows m' q')
      (same : ReverseWing.tokens front=ReverseWing.tokens head) {n}
      (action : AnchorRead v false finger c result n) :
      WingRead v finger false (head.append (.step c (.done _))) (front.append result) (n+12)
  | right {p m q : Old} {p' m' q' : End}
      (c : HeldCell tab p m) (tail : HeldSites tab m q)
      (result : HeldSites rows p' m') (back : HeldSites rows m' q')
      (same : ReverseWing.tokens back=ReverseWing.tokens tail) {n}
      (action : AnchorRead v true finger c result n) :
      WingRead v finger true (.step c tail) (result.append back) (n+12)

theorem WingTrace.execute (trace : WingTrace v d old s work es) (finger : Cursor D x)
    (at_ : x=if d then p.point.1 else q.point.1) :
    ∃time,WingRead v finger d old s time ∧
      time≤34*(work+(es.map (PhaseEvent.work W)).sum)+478 := by
  cases trace with
  | left head c front result same action bound ordered model width =>
    obtain ⟨t,run,bill⟩ := action.execute finger (at_ ▸ ⟨width.le,le_rfl⟩) bound ordered model width
    exact ⟨_,.left head c front result same run,by omega⟩
  | right c tail result back same action bound ordered model width =>
    obtain ⟨t,run,bill⟩ := action.execute finger (at_ ▸ ⟨le_rfl,width.le⟩) bound ordered model width
    exact ⟨_,.right c tail result back same run,by omega⟩

end DCH.Merger.Historical

module

public import DCH.Merger.ReverseRefine
public import DCH.Merger.SecondTrace
public import DCH.Merger.ReestablishPublicationWork
import Mathlib.Tactic

/-! Run a reverse interval from the finger at its left crossing.
The two splits of the inner site table and the scan of the clipped
outer chain are charged separately. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Reestablish
open Set Overlay OracleArray TreeSplitter Historical
open scoped Classical
variable {S V T E : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable T}
local notation "A" => ColumnArray (UpperChain T)
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd T S K
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K

local notation "D" => UpperChain (discretize S K)
local notation "W" => sharpWindows T (discretize S K)
variable {a b : EdgeEquality T S K} {e f : EdgeEquality S T G} {arr : ColumnArray (UpperChain T)}
  {cells : HeldSites tab (.equality a) (.equality b)}
  {bs : List (StoredBand T S K)} {es : List (PhaseEvent T S K)} {work : ℕ}

/-- The interval lookup and fresh payload are computed by the caller.
Both equalities are the actual inputs to the two split operations. -/
def RefineSegment (tab : CandidateTable T) (x y : Point) (s : Slice (SiteInput T))
    (finger : Cursor D x.1) (seg : HeldSegment S K tab) (time : ℕ) : Prop :=
  seg.a.point=x ∧ seg.b.point=y ∧
    ∃(array : AlignedArray D seg.a.point.1 seg.b.point.1) (bands : List Inv) (setup steps : ℕ),
      ArrayRead finger seg.a.point.1 seg.b.point.1 array setup ∧
      RefineOrdinary (discretize S K) (.equality seg.a) (.equality seg.b) (.fresh s) array bands steps ∧
      KeptPayloads tab bands seg.cells ∧ time=setup+steps+8

theorem refine_segment (finger : Cursor D e.point.1) (left : a.point=e.point) (right : b.point=f.point)
    (width : e.point.1<f.point.1)
    {log : RecordedEvents W (.equality a) (.equality b) (.fresh (tab.interval arr e.point f.point).handle) es}
    (ordered : EventList W (.equality a) (.equality b) es) (built : log.Production bs work)
    (saved : KeptPayloads tab bs cells) :
    ∃time,RefineSegment tab e.point f.point (tab.interval arr e.point f.point).handle finger ⟨a,b,cells⟩ time ∧
      time≤34*(work+(es.map (PhaseEvent.work W)).sum)+18*openColumns D e.point.1 f.point.1+103 := by
  have pos : e.point.1∈Icc a.point.1 b.point.1 := by rw [left,right];exact ⟨le_rfl,width.le⟩
  obtain ⟨array,setup,scanned,charge⟩ := finger.read_array pos
  obtain ⟨steps,run,used⟩ := refine_ordinary built.output (KeptPayloads.ordinary saved) ordered.realized array
  have rays := measured_events W es ordered.realized
  refine ⟨_,⟨left,right,array,bs,setup,steps,scanned,run,saved,rfl⟩,?_⟩
  rw [←left,←right]
  dsimp only [SiteEnd.point] at used
  omega

end DCH.Merger.Reestablish

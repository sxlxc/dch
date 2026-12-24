module

public import DCH.Merger.Machine.ScanPivotLedger
import Mathlib.Tactic

/-! Output bookings come from the executed tree itself. Candidate-frame preservation applies at the actual split rank and at each inversion trim before the recursive calls. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay OracleArray Cslib.Algorithms.Lean
open scoped Classical

variable {S T V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "U" => discretize T G
local notation "W" => sharpWindows S (discretize T G)
local notation "End" => SiteEnd S T G
local notation "EqEnd" => EdgeEquality S T G
local notation "Event" => PhaseEvent S T G
local notation "Input" => SiteInput S
local notation "Reply" => ScanReply EdgeLabels EdgeLabels
variable {sta : EdgeTape (UpperChain S) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels}
  {value : SiteEnd S T G → PhaseRef}

local notation "IE" => InitialEnd S T (discretize T G) G
local notation "D" => UpperChain (discretize T G)
local notation "sorted" => upperChain_increasing (discretize T G)
variable {route : Router} {base : ColumnArray (UpperChain S)} {validBase : ∀x,base.Valid x}
local notation "fits_" => Router.Fits route sta mov value



namespace Shared
open OracleArray.ProbeTree.Interval
local notation "IAnswer" => OracleArray.ProbeTree.Interval.Answer
local notation "ask" => OracleArray.ProbeTree.Interval.query
variable {ι : Type} {t : FingerTree.Links ι ℕ} {L : FingerTree.Layout t}
  {sl : Slice (SiteInput S)} {p q : SiteEnd S T G} {s : PayloadState S}
  {load : ι → Candidate S} {f : PayloadQuery s p q}


namespace Incremental
open OracleArray.ProbeTree.Replay
open Exact

variable {es : List (PhaseEvent S T G)}
  {log : RecordedEvents (sharpWindows S (discretize T G)) p q s es} {left right : PhaseRef}
  {out : List SourcePacket} {work send after split : ℕ}
  {rows : SliceRows p.point q.point s.rows}
  {frame : CandidateFrame table p.point q.point s.rows}
  {inner : AlignedArray (UpperChain S) p.point.1 q.point.1}
  {outer : AlignedArray (UpperChain (discretize T G)) p.point.1 q.point.1}
  {bands : List (StoredBand S T G)} {replies : List (ScanReply EdgeLabels EdgeLabels)}
  {ports : ProbeTree.Interval.Ports L} {task : Task L s}

def Framed (table : CandidateTable S) (bands : List (StoredBand S T G)) :=
  ∀ p q s, StoredBand.normal p q s ∈ bands →
    CandidateFrame table p.point q.point s.rows ∧ SliceRows p.point q.point s.rows

theorem framed (frame : CandidateFrame table p.point q.point s.rows)
    (plan : log.Output bands split) : Framed table bands := by
  induction log generalizing bands split with
  | stop =>
    rcases plan with ⟨_,rfl,_⟩|⟨f,a,_,rows,rfl,_⟩
    · intro p q s mem;cases mem
    · intro p q s mem
      obtain ⟨rfl,rfl,rfl⟩ := StoredBand.normal.inj (List.mem_singleton.mp mem)
      exact ⟨frame,rows⟩
  | selected a _ origin _ _ _ _ l r =>
    obtain ⟨F,G,_,_,front,back,rfl,rfl⟩ := plan
    obtain ⟨lf,rf⟩ := frame.ssplit a.rank a.bound
    intro p q s mem
    rcases List.mem_append.mp mem with h|h
    · exact l (by simpa only [SiteEnd.point,origin,PayloadPivot.row,PayloadPivot.left,PayloadState.fresh] using lf)
        front p q s h
    · exact r (by simpa only [SiteEnd.point,origin,PayloadPivot.row,PayloadPivot.right,PayloadState.fresh] using rf)
        back p q s h
  | inverted a e g hit _ _ l r =>
    obtain ⟨F,G,_,_,front,back,rfl,rfl⟩ := plan
    obtain ⟨lf,rf⟩ := frame.ssplit a.rank a.bound
    intro p q s mem
    rcases List.mem_append.mp mem with h|h
    · exact l (lf.trimHigh e.point hit.left.2.le) front p q s h
    · rcases List.mem_cons.mp h with h|h
      · cases h
      · exact r (rf.trimLow g.point hit.right.1.le) back p q s h

theorem Ready.book (z : Ready route L load bands after) (wf : Framed table bands) :
    Book table L (bands.flatMap StoredBand.slots) after := by
  induction z with
  | nil => exact .nil
  | normal x h _ _ ih =>
    obtain ⟨f,rows⟩ := wf _ _ _ List.mem_cons_self
    exact .cons (.saved x h f rows) (ih fun a b u mem => wf a b u (List.mem_cons_of_mem _ mem))
  | inverted _ ih => exact ih fun a b u mem => wf a b u (List.mem_cons_of_mem _ mem)

theorem Linked.book (z : Linked route sta mov log rows frame inner outer ports load task left right
    bands out work after) : Book table L (bands.flatMap StoredBand.slots) after := by
  apply z.ready.book
  obtain ⟨_,_,_,_,_,plan,_⟩ := z
  exact framed frame plan

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot

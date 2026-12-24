module

public import DCH.Merger.Machine.ScanPivotExactRun
import Mathlib.Tactic

/-! All terminal bands carry the same level-linked index, endpoint fingers and previous geometric tests needed for the next invocation. The post-credit is the sum over exactly these saved handles. -/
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


namespace Exact
open OracleArray.ProbeTree.Replay


inductive Ready (route : Router) (L : FingerTree.Layout t) (load : ι → Candidate S) :
    List (StoredBand S T G) → ℕ → Prop
  | nil : Ready route L load [] 0
  | normal {p q s bs k} (task : Task L s) (hist : History s)
      (idx : Indexed route L load s.rows) (tail : Ready route L load bs k) :
      Ready route L load (.normal p q s::bs) (credit task+k)
  | inverted {e g bs k} (tail : Ready route L load bs k) :
      Ready route L load (.inverted e g::bs) k

theorem Ready.append {bs cs : List (StoredBand S T G)} {i j : ℕ}
    (x : Ready route L load bs i) (y : Ready route L load cs j) :
    Ready route L load (bs++cs) (i+j) := by
  induction x with
  | nil => simpa using y
  | normal x h index _ ih =>
    rw [Nat.add_assoc]
    exact .normal x h index ih
  | inverted _ ih => exact .inverted ih

variable {es : List (PhaseEvent S T G)}
  {log : RecordedEvents (sharpWindows S (discretize T G)) p q s es} {left right : PhaseRef}
  {out : List SourcePacket} {work send after : ℕ}
  {rows : SliceRows p.point q.point s.rows}
  {frame : CandidateFrame table p.point q.point s.rows}
  {inner : AlignedArray (UpperChain S) p.point.1 q.point.1}
  {outer : AlignedArray (UpperChain (discretize T G)) p.point.1 q.point.1}
  {bands : List (StoredBand S T G)} {replies : List (ScanReply EdgeLabels EdgeLabels)}
  {ports : ProbeTree.Interval.Ports L} {task : Task L s}

theorem Events.ready (z : Events route ports load log task left right replies out bands work send after) :
    Ready route L load bands after := by
  induction log generalizing left right replies bands out work send after with
  | stop =>
    obtain ⟨_,_,h⟩ := z
    rcases h with ⟨_,_,_,rfl,rfl⟩|⟨f,a,next,_,rfl,_,rfl,⟨hist⟩,idx⟩
    · exact .nil
    · exact .normal next hist idx .nil
  | selected _ _ _ _ _ _ _ l r =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,left,right,rfl,_,_,_,rfl⟩ := z
    exact (l left).append (r right)
  | inverted _ _ _ _ _ _ l r =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,left,right,rfl,_,_,_,rfl⟩ := z
    exact (l left).append (.inverted (r right))

theorem Linked.ready (z : Linked route sta mov log rows frame inner outer ports load task left right
    bands out work after) : Ready route L load bands after := by
  obtain ⟨_,_,_,_,_,_,_,go,_⟩ := z
  exact Events.ready go

end Exact
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot

module

public import DCH.Merger.Machine.ScanPivotStored
public import DCH.Merger.InitialReady
import Mathlib.Tactic

/-! Identify the exact numeric states installed by the creation sweep. A selected pair was paused by a fresh query. Sites incident to an equality only store their endpoint fingers. -/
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

open Seeding

inductive Initial (arc : Archived table p q) : ℕ → Prop
  | edge (border : (signal p).crossing=true ∨ (signal q).crossing=true) : Initial arc 0
  | pause (f : PayloadQuery (.fresh arc.saved.rows) p q) (a : PayloadPause f)
      (eq : arc.saved=a.saved) : Initial arc f.answer.2

inductive SeedQueue (table : CandidateTable S) : List (Exchange.Record table T G) → ℕ → Prop
  | nil : SeedQueue table [] 0
  | cons {p q m n rs} {arc : Archived table p q} (head : Initial arc m) (tail : SeedQueue table rs n) :
      SeedQueue table (⟨p,q,.payload arc⟩::rs) (m+n)

variable {m n : ℕ} {arr last : ColumnArray (UpperChain S)}

theorem SeedQueue.append {xs ys : List (Exchange.Record table T G)}
    (x : SeedQueue table xs m) (y : SeedQueue table ys n) :
    SeedQueue table (xs++ys) (m+n) := by
  induction x with
  | nil => simpa using y
  | cons a _ ih =>
    rw [Nat.add_assoc]
    exact .cons a ih

theorem seeded {arc : Archived table p q} {c : StoredCell p q}
    (call : SeedCell table arr c m) (same : arc.cell=c) : Initial arc m := by
  cases call with
  | equality p q rows edge ord =>
    apply Initial.edge
    cases p <;> cases q <;> first | exact .inl rfl | exact .inr rfl | simp [Updated.OldEquality] at edge
  | selected a b rows sep pause =>
    change StoredCell.suspended a b arc.saved _ _ _=_ at same
    have eq := (StoredCell.suspended.inj same)
    obtain ⟨s,h,f⟩ := arc
    change s=pause.saved at eq
    subst s
    exact .pause (.fresh rows) pause rfl

theorem segment {sites : StoredSites p q} {cells : HeldSites table p q}
    (keep : Carries table sites cells) (seed : SeedTrace table arr sites last m) :
    ∃cost,SeedQueue table (Exchange.stored cells) cost ∧ cost≤m := by
  induction keep generalizing arr m with
  | done =>
    cases seed
    exact ⟨0,.nil,le_rfl⟩
  | step arc _ ih =>
    cases seed with
    | step arr start rest =>
      obtain ⟨k,queue,fee⟩ := ih rest
      exact ⟨_,.cons (seeded start rfl) queue,by omega⟩

theorem boot_queue {cs : List (PointCertificate S T G)} {xs : List (HeldSegment T G table)}
    (sweep : Seeding.Load table cs arr xs last m n) :
    ∃cost,SeedQueue table (Seeding.records xs) cost ∧ cost≤m := by
  induction sweep with
  | done => exact ⟨_,.nil,le_rfl⟩
  | step _ _ trace keep _ ih =>
    obtain ⟨_,head_,paid⟩ := segment keep trace
    obtain ⟨_,tail,fee⟩ := ih
    exact ⟨_,head_.append tail,by omega⟩

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot

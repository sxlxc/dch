module

public import DCH.Merger.Machine.ScanPivotOpening
public import DCH.Splitter.ProbeSplit
import Mathlib.Tactic

/-! Represent one closed splitter by a root pointer. Queries use the geometric tests on the pointed-to candidate and carry its source label. The same stored root supports resumption and the invalid-boundary reopening case. -/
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



open OracleArray.ProbeTree

abbrev Candidate (S : Finset Point) := ProbeTree.Item (SiteInput S) (Option PhaseRef)

/-- This representation is independent of the future color tests. -/
def Stored (r : Router) (s : PayloadState S) (root : ProbeTree.Node (Candidate S)) :=
  root=resident s.rows (labels r s) s.state

def query (root : ProbeTree.Node (Candidate S)) (red blue : Option Point) :=
  walk (ProbeTree.Item.inspect (fun v => v.test red blue)) root

variable {p q : SiteEnd S T G} {s : PayloadState S} {f : PayloadQuery s p q}
  {root : ProbeTree.Node (Candidate S)} {ref : PhaseRef}

theorem Stored.space (held : Stored route s root) : root.cells≤s.rows.size+1 := by
  rw [held]
  exact linear _ _

theorem Stored.accept (held : Stored route s root) (a : PayloadPivot f) :
    query root p.redExit q.blueExit =
      (.found (.real a.row (labels route s (a.rank+1))),f.answer.2) := by
  have same := search s.rows (labels route s) s.state f.change
    (fun v => v.test p.redExit q.blueExit) f.bits
  change walk _ _ = (answer _ _ f.answer.1,f.answer.2) at same
  rw [a.observed,answer] at same
  rw [query,held,same]
  simp [tagged,a.bound,PayloadPivot.row]

theorem Stored.returned (held : Stored route s root) (a : PayloadPivot f) :
    Returned route f ref ↔
      query root p.redExit q.blueExit=(.found (.real a.row (some ref)),f.answer.2) := by
  rw [held.accept a]
  simp only [Prod.mk.injEq,ProbeTree.Answer.found.injEq,ProbeTree.Item.real.injEq,
    true_and,and_true,labels,Nat.add_sub_cancel]
  exact ⟨fun hit => hit.index a,pivot a⟩

theorem Stored.suspend (held : Stored route s root) (a : PayloadPause f) :
    ∃next,query root p.redExit q.blueExit=(.pause next,f.answer.2) ∧
      Stored route a.saved next ∧ f.answer.2+a.saved.credit≤s.credit+1 := by
  have same := search s.rows (labels route s) s.state f.change
    (fun v => v.test p.redExit q.blueExit) f.bits
  change walk _ _ = (answer _ _ f.answer.1,f.answer.2) at same
  rw [a.observed,answer] at same
  exact ⟨_,by rw [query,held]; exact same,rfl,a.charge⟩

variable {K : Finset Shortcut} {x y : PointCertificate S V K}
  {a : Former x T (discretize T G) G} {b : Former y T (discretize T G) G}

theorem Stored.reopen (held : Stored route s root) (op : StoredOpening a b s)
    {point : Point} {h : ℝ} {chosen : Option PhaseRef} :
    Reopened route op point h chosen ↔
    ∃v label,query root a.red b.blue=(.found (.real v label),op.work) ∧
      point=v.p ∧ (if h<v.p.2 then some none else label.map some)=some chosen := by
  have same := search s.rows (labels route s) s.state op.history
    (fun v => v.test a.red b.blue) op.bits
  dsimp only at same
  rw [op.observed,answer] at same
  rw [reopened_iff,query,held,same]
  simp [tagged,op.bound,labels,Router.pivot,StoredOpening.work]

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot

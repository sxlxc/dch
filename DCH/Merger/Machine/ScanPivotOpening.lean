module

public import DCH.Merger.Machine.ScanPivotTree
public import DCH.Merger.Machine.ScanReopen
import Mathlib.Tactic

/-! A resumed splitter can terminate with an inverted vertex. Carry the point and optional guard reference together on the terminating inspection, then use the outer split height to classify it. -/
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



variable {K : Finset Shortcut} {p q : PointCertificate S V K} {s : PayloadState S}
  {a : Former p T (discretize T G) G} {b : Former q T (discretize T G) G}

/-- A specification of the data on a candidate row, with the two sentinel
positions excluded. The inspection index starts at one. -/
def marked (route : Router) (s : PayloadState S) (i : ℕ) :
    Option (Point × Option PhaseRef) :=
  if h : 0 < i ∧ i-1 < s.rows.size then
    some ((s.rows.get (i-1) h.2).p,labels route s i)
  else none

def Reopened (route : Router) (op : StoredOpening a b s) (x : Point) (y : ℝ)
    (chosen : Option PhaseRef) : Prop :=
  ∃ref,Inspections (s.rows.oracle (fun v => v.test a.red b.blue) op.colors op.bits)
    (marked route s) (s.state.shrink op.history) op.work (some (some (x,ref))) ∧
    (if y<x.2 then some none else ref.map some)=some chosen

theorem reopened_iff {op : StoredOpening a b s} {x : Point} {y : ℝ} {chosen : Option PhaseRef} :
    Reopened route op x y chosen ↔
      x=(s.rows.get op.i op.bound).p ∧
      route.pivot (s.rows.first+op.i) (s.rows.get op.i op.bound).p y=some chosen := by
  have got := inspected_cut (s:=s) op.observed (marked route s)
  have hit : marked route s (op.i+1) =
      some ((s.rows.get op.i op.bound).p,route.choose (s.rows.first+op.i)) := by
    simp only [marked, Nat.zero_lt_succ, Nat.add_sub_cancel, op.bound,
      and_self, dite_true, labels]
  rw [hit] at got
  constructor
  · rintro ⟨ref,seen,decide_⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj <| Option.some.inj <| Option.some.inj (got.unique seen).2
    exact ⟨rfl,decide_⟩
  · rintro ⟨rfl,pick⟩
    exact ⟨_,got,pick⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot

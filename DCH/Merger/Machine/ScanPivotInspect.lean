module

public import DCH.Merger.Machine.ScanPivotEmit
public import DCH.Merger.Machine.ScanTreeCall
import Mathlib.Tactic

/-! The retained record and the number of search rounds are determined by the tested colors. At a cut this is the item from the terminating inspection, including its associated label. -/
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



open ProtectedSearch

theorem Inspections.unique {n : ℕ} {c : ProtectedColoring n} {α : Type} {s : State c}
    {f : Oracle c} {row : ℕ → α} {i j : ℕ} {x y : Option α}
    (one : Inspections f row s i x) (two : Inspections f row s j y) : i=j ∧ x=y := by
  induction one generalizing j y with
  | found first =>
    cases two with
    | found => exact ⟨rfl,rfl⟩
    | stopped other | more other => cases first.symm.trans other
  | stopped first =>
    cases two with
    | stopped => exact ⟨rfl,rfl⟩
    | found other | more other => cases first.symm.trans other
  | more first _ ih =>
    cases two with
    | found other | stopped other => cases first.symm.trans other
    | more other tail =>
      have same := first.symm.trans other
      cases same
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

theorem inspected_cut {α : Type} {s : PayloadState S} {color : ProtectedColoring s.rows.size}
    {test : SiteInput S → Bool × Bool} {bits : s.rows.Realizes test color}
    {shrink : s.old.Shrinks color} {rank : ℕ} {hit : color.Uncolored rank}
    (ok : (s.rows.query s.state shrink test bits).1=.cut rank hit) (row : ℕ → α) :
    Inspections (s.rows.oracle test color bits) row (s.state.shrink shrink)
      (s.rows.query s.state shrink test bits).2 (some (row rank)) := by
  let reads := s.rows.oracle test color bits
  let start := s.state.shrink shrink
  have log := inspected reads row start
  unfold Slice.query at ok ⊢
  dsimp only at ok ⊢
  cases eq : (OracleArray.State.query reads start).reply with
  | pause =>
    unfold reads start at eq
    rw [eq] at ok
    contradiction
  | split i free =>
    rw [eq,retain] at log
    unfold reads start at eq
    rw [eq] at ok
    change Slice.Answer.cut (s:=s.rows) i free=Slice.Answer.cut rank hit at ok
    obtain rfl := Slice.Answer.cut.inj ok
    exact log

theorem Returned.index {p q : End} {s : PayloadState S} {f : PayloadQuery s p q} {ref : PhaseRef}
    (seen : Returned route f ref) (a : PayloadPivot f) :
    route.choose (s.rows.first+a.rank)=some ref := by
  have got := inspected_cut (s:=s) a.observed (labels route s)
  simpa only [labels,Nat.add_sub_cancel] using Option.some.inj (got.unique seen).2

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot

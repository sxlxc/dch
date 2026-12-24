module

public import DCH.Merger.Machine.ScanPivotHeader
import Mathlib.Tactic

/-! Mounting an equality-adjacent search uses the two fingers already carried by an open splitter. Its one header cell contains sentinel pairs and no links to any child search layouts. -/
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

def firstTip (r : Router) (sl : Slice (SiteInput S)) :=
  tagged sl (labels r (.fresh sl)) 1

def lastTip (r : Router) (sl : Slice (SiteInput S)) :=
  tagged sl (labels r (.fresh sl)) sl.size

/-- Empty intervals store the opposite sentinel in each of the two
endpoint slots. This covers a trim that removes the entire interval. -/
theorem emptyTips (r : Router) {sl : Slice (SiteInput S)} (zero : sl.size=0) :
    firstTip r sl=.high ∧ lastTip r sl=.low := by
  simp [firstTip,lastTip,tagged,zero]

variable {p q : SiteEnd S T G} {s : PayloadState S} {f : PayloadQuery s p q}

/-- End fingers for the two children are exactly the old end fingers and
the row with label returned by the parent query. -/
theorem splitTips (r : Router) (a : PayloadPivot f) :
    firstTip r a.left=firstTip r s.rows ∧
    lastTip r a.left=.real a.row (labels r s (a.rank+1)) ∧
    firstTip r a.right=.real a.row (labels r s (a.rank+1)) ∧
    lastTip r a.right=lastTip r s.rows := by
  have bound := a.bound
  have lenL : a.left.size=a.rank+1 := by simp [PayloadPivot.left,Slice.left]
  have lenR : a.right.size=s.rows.size-a.rank := by simp [PayloadPivot.right,Slice.right]
  have ha : 1≤a.left.size := by omega
  have hb : 1≤a.right.size := by omega
  have hc : 1≤s.rows.size := by omega
  simp only [firstTip,lastTip,tagged,one_ne_zero,ha,hb,hc,Nat.le_refl,
    show a.left.size≠0 by omega,show a.right.size≠0 by omega,show s.rows.size≠0 by omega,
    ↓reduceDIte,ProbeTree.Item.real.injEq]
  simp only [lenL,lenR]
  simp only [PayloadPivot.row,PayloadPivot.left,PayloadPivot.right,Slice.left,Slice.right,
    labels,PayloadState.fresh,Slice.get,Nat.add_sub_cancel,
    Nat.add_zero,Slice.sub]
  simp [Nat.add_assoc,show a.rank+(s.rows.size-a.rank-1)=s.rows.size-1 by omega]

def price (p q : End) (sl : Slice (SiteInput S)) : ℕ :=
  if boundary p q then 1 else prepare sl

theorem price_le (p q : End) (sl : Slice (SiteInput S)) : price p q sl ≤ prepare sl := by
  unfold price prepare
  split <;> omega

/-- A mount is charged for one new record if the endpoint guard is open.
Otherwise the linked build remains an explicit part of setup. -/
def Mount (route : Router) (p q : End) (sl : Slice (SiteInput S)) (ptr : Root S) (work : ℕ) :=
  if boundary p q then
    ptr=header .low .high (firstTip route sl) (lastTip route sl) ∧ work=1
  else Assemble route (.fresh sl) ptr work

theorem mount (route : Router) (p q : End) (sl : Slice (SiteInput S)) :
    ∃ptr k,Mount route p q sl ptr k ∧ Held route p q (.fresh sl) ptr ∧ k≤price p q sl := by
  by_cases one : boundary p q
  · exact ⟨front route sl,1,by rw [Mount,ite_eq_left one];exact ⟨rfl,rfl⟩,
      .inr ⟨one,rfl,rfl⟩,by rw [price,ite_eq_left one]⟩
  · obtain ⟨ptr,k,prep,stored,fee⟩ := assemble route sl
    exact ⟨ptr,k,by rwa [Mount,ite_eq_right one],.inl stored,by rwa [price,ite_eq_right one]⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot

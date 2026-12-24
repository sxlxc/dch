module

public import DCH.Merger.Machine.ScanPivotResident
import Mathlib.Tactic

/-! Passing the observed marked leaf to the balanced splitter produces the inclusive subchains used by Phase I. The resulting clock counts the linked search and the tree repair separately. -/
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



open OracleArray.ProbeTree FingerTree

abbrev Wired (S : Finset Point) := ProbeTree.Node (ProbeTree.Cell (SiteInput S) (Option PhaseRef))

structure Connected (r : Router) (s : PayloadState S) (ptr : Wired S) (budget : ℕ) : Prop where
  leaves : ∃tips,Backed s.rows tips budget ∧ ptr=loaded s.rows (labels r s) tips s.state

variable {p q : SiteEnd S T G} {s : PayloadState S} {f : PayloadQuery s p q}
  {ptr : Wired S} {B : ℕ}

theorem Connected.exists (route : Router) (s : PayloadState S)
    (cur : Cursor (SiteInput S)) (ok : cur.items=s.rows.items) :
    ∃ptr,Connected route s ptr cur.credit := by
  obtain ⟨tips,live⟩ := backed_cursor s.rows cur ok
  exact ⟨_,⟨tips,live,rfl⟩⟩

theorem Connected.space (held : Connected route s ptr B) : ptr.cells≤s.rows.size+1 := by
  obtain ⟨_,_,rfl⟩ := held.leaves
  exact linear _ _

theorem Connected.accept (held : Connected route s ptr B) (a : PayloadPivot f) :
    ∃l r time,ProbeTree.split (fun v => v.test p.redExit q.blueExit) ptr=
      (.found a.row (labels route s (a.rank+1)) l r,time) ∧
      l.items=a.left.items ∧ r.items=a.right.items ∧
      s.state.moves+time+l.splitCredit+r.splitCredit+a.left.credit+a.right.credit≤
        B+sizeCredit s.rows.size+s.rows.credit+75 := by
  obtain ⟨tips,backed,rfl⟩ := held.leaves
  exact ProbeTree.cut (s:=s.rows) (labels route s) backed a.bound a.observed

theorem Connected.returned (held : Connected route s ptr B) (a : PayloadPivot f) {ref : PhaseRef}
    (hit : Returned route f ref) :
    ∃l r time,ProbeTree.split (fun v => v.test p.redExit q.blueExit) ptr=
      (.found a.row (some ref) l r,time) ∧
      l.items=a.left.items ∧ r.items=a.right.items ∧
      s.state.moves+time+l.splitCredit+r.splitCredit+a.left.credit+a.right.credit≤
        B+sizeCredit s.rows.size+s.rows.credit+75 := by
  simpa only [labels,Nat.add_sub_cancel,hit.index a] using held.accept a

theorem Connected.suspend (held : Connected route s ptr B) (a : PayloadPause f) :
    ∃next,ProbeTree.split (fun v => v.test p.redExit q.blueExit) ptr=
      (.pause next,f.answer.2) ∧ Connected route a.saved next B ∧
      f.answer.2+a.saved.credit≤s.credit+1 := by
  obtain ⟨tips,backed,rfl⟩ := held.leaves
  exact ⟨_,(ProbeTree.paused (s:=s.rows) (labels route s) tips a.observed).1,
    ⟨tips,backed,rfl⟩,a.charge⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot

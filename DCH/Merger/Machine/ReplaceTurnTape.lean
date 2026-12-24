module

public import DCH.Merger.Machine.ReplaceTurnLinks

/-! The stationary edge tape is the view obtained by reading a held shell. The rank of that shell is a proof index. No tape is allocated on a side change. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean ClipAccess
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Switch
variable {h : Storage} {root : ℕ} {xs : List Cell} {u w : Cell}

theorem source_at (xs : List Cell) (i : ℕ) (b : i<xs.length) :
    Sweep.SourceEdge xs xs[i] (xs[min (i+1) (xs.length-1)]'(by omega)) := by
  refine ⟨xs.take i,xs.drop (i+1),?_,?_⟩
  · rw [←List.drop_eq_getElem_cons b,List.take_append_drop]
  · rw [Sweep.tip,List.head?_drop]
    by_cases t : i+1<xs.length
    · simp only [List.getElem?_eq_getElem t,min_eq_left (show i+1≤xs.length-1 by omega),Option.getD_some]
    · rw [List.getElem?_eq_none (by omega)]
      have e : min (i+1) (xs.length-1)=i := by omega
      simp only [e,Option.getD_none]

/-- A cursor at rank `i` is represented by its source address. -/
def view (h : Storage) (xs : List Cell) : EdgeTape (xs.map Cell.point) EdgeLabels :=
  ⟨Array.ofFn fun i : Fin xs.length => (inspect h xs[i.val].addr).ret, by simp⟩

theorem origin (path : Thread h root xs) (ord : sortedCells xs) : OriginTape xs (view h xs) := by
  constructor
  intro i b
  have m : i<xs.length := by simpa using b
  have hit := inspect_edge path ord (source_at xs i m)
  simp only [view,EdgeTape.atEdge,Array.getElem_ofFn,edgeAt,List.length_map,List.getElem_map]
  exact hit.2

def AtSource (h : Storage) (xs : List Cell) {ps : List Point}
    (t : EdgeTape ps EdgeLabels) :=
  ∀i,∀b : i<ps.length,∃m : i<xs.length,
    (inspect h xs[i].addr).ret=t.atEdge i b ∧ (inspect h xs[i].addr).time=16

theorem from_source {U : Finset Point} (path : Thread h root xs)
    (pts : xs.map Cell.point=UpperChain U) :
    ∃t : EdgeTape (UpperChain U) EdgeLabels,AtSource h xs t ∧ OriginTape xs t := by
  have ord := source_order pts
  rw [←pts]
  refine ⟨view h xs,?_,origin path ord⟩
  intro i b
  have m : i<xs.length := by simpa using b
  refine ⟨m,?_,rfl⟩
  simp only [view,EdgeTape.atEdge,Array.getElem_ofFn]

end Switch

end DCH.Merger.Physical.PaperReplace

module

public import DCH.Merger.Machine.SourceFaceIndex
public import DCH.Merger.Machine.StationRanks

/-! Read two consecutive edge labels on the source thread. A terminal cell points to no further edge and represents a singleton for the cursor. -/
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

def label (h : Storage) (i : ℕ) : EdgeNames :=
  (follow h i 1).map (fun j => (i,j))

theorem at_vertex (path : Thread h root xs) (ord : sortedCells xs) (m : u∈xs) :
    NamesAt xs u.point (label h u.addr) := by
  intro a b arc range
  have left := range.1
  have right := range.2
  have present : u=a := by
    obtain ⟨pre,tail,rfl,rfl⟩ := arc
    obtain ⟨_,last,cross⟩ := List.pairwise_append.mp ord
    rcases List.mem_append.mp m with first|rest
    · exact (not_lt_of_ge left (cross _ first _ List.mem_cons_self)).elim
    rcases List.mem_cons.mp rest with eq|rest
    · exact eq
    cases tail with
    | nil => cases rest
    | cons v ys =>
      change u.point.1<v.point.1 at right
      rcases List.mem_cons.mp rest with rfl|after_
      · exact (lt_irrefl _ right).elim
      exact (not_lt_of_ge (le_of_lt right)
        ((List.pairwise_cons.mp (List.pairwise_cons.mp last).2).1 _ after_)).elim
  subst a
  unfold label
  rw [real_next path arc (lt_of_le_of_lt left right)]
  rfl

theorem follow_edge (path : Thread h root xs) (arc : Sweep.SourceEdge xs u w) :
    (follow h u.addr 1).getD u.addr=w.addr := by
  obtain ⟨pre,tail,eq,rfl⟩ := arc
  rw [next_at path eq]
  cases tail <;> rfl

/-- The two successor fields and the payload at the second shell.
The caller already holds the address of the first shell. -/
def inspect (h : Storage) (i : ℕ) : TimeM ℕ EdgeLabels := do
  TimeM.tick 16
  let j := (follow h i 1).getD i
  pure ⟨label h i,label h j,((payloadAt h j).getD (0,0)).1⟩

theorem inspect_edge (path : Thread h root xs) (ord : sortedCells xs) (arc : Sweep.SourceEdge xs u w) :
    let r := inspect h u.addr
    r.time=16 ∧ r.ret.last=w.point.1 ∧
      NamesAt xs u.point r.ret.left ∧ NamesAt xs w.point r.ret.right := by
  have hit := payload_at (Chain.hasPayload path.cells arc.members.2)
  simp only [inspect,TimeM.time_bind,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_tick,
    TimeM.time_pure,follow_edge path arc,hit,Option.getD_some]
  exact ⟨rfl,trivial,at_vertex path ord arc.members.1,at_vertex path ord arc.members.2⟩

end Switch

end DCH.Merger.Physical.PaperReplace

module

public import DCH.Merger.Machine.ReplaceStartSchedule
public import DCH.Merger.Machine.BridgeResidentArcs

/-! The slope comparison at a transverse crossing decides which of
the two source edges supplies the outgoing finger. The incoming finger
uses the opposite endpoint of the other edge. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup

namespace Matching
variable {I : Inputs} {xs : List Cell} {z : Tagged} {zs : List Tagged}

variable {t : Leads} {ms : List Match} {v w : Match} {g : Bool} {q : Point}

def Leads.source (t : Leads) (d : Bool) := if d then t.right else t.left

structure Shared (I : Inputs) (t : Leads) : Prop extends Leads.Canonical I t where
  aliasing : ∀c∈t.visible,c∈t.left ∨ c∈t.right

def Match.fromRight (v : Match) : Bool :=
  decide (edgeSlope v.right.1.point v.right.2.point < edgeSlope v.left.1.point v.left.2.point)

def Match.enter (v : Match) := if v.fromRight then v.right.1 else v.left.1
def Match.leave (v : Match) := if v.fromRight then v.left.2 else v.right.2

def Match.payload (v : Match) (g : Bool) : Data :=
  if g then ⟨v.enter,v.leave,v.bridge.2⟩ else ⟨v.leave,v.enter,v.bridge.1⟩

structure AcrossPair (S T : Finset Point) (l r a b : Point) : Prop where
  start : l∈S
  stop : r∈T
  adj : Adjacent (upperVertices (S∪T : Finset Point)) l r
  event : BridgeEvent S T l r a b

theorem orient {S T : Finset Point} {us vs : List Cell} {a b : Cell × Cell} {l r : Point}
    (one : Across S q us a) (two : Across T q vs b)
    (slope : edgeSlope a.1.point a.2.point < edgeSlope b.1.point b.2.point)
    (adj : Adjacent (upperVertices (S∪T : Finset Point)) l r)
    (span : q.1∈Set.Ioo l.1 r.1) : AcrossPair S T l r a.1.point b.2.point := by
  obtain ⟨x,y,edge,xs,yt,xa,by',_,_⟩ := transverse_sources one.adj two.adj one.span two.span
    one.height two.height slope
  have eq := event_edge_unique upperVertex_x_injective adj edge .finite span
    ⟨xa.trans_lt one.span.1,two.span.2.trans_le by'⟩
  obtain ⟨ll,rr⟩ := Prod.mk.inj eq
  exact ⟨ll ▸ xs,rr ▸ yt,adj,.transverse a.2.point b.1.point q one.adj two.adj
    one.span two.span one.height two.height slope span⟩

theorem Match.Valid.facing (a : v.Valid I t) (gp : GeneralPosition I.points) (ex : exclusive I) :
    AcrossPair (I.side v.fromRight).toFinset (I.side (!v.fromRight)).toFinset
      v.bridge.1.point v.bridge.2.point v.enter.point v.leave.point ∧
    v.enter∈t.source v.fromRight ∧ v.leave∈t.source (!v.fromRight) := by
  have unequal := crossing_slopes gp ex a.left.adj a.right.adj a.left.height a.right.height
  have span := a.assigned.2.1
  rw [a.finite] at span
  unfold enter leave
  rcases lt_or_gt_of_ne unequal with h|h
  · rw [show v.fromRight=false by simp [fromRight,h.not_gt]]
    exact ⟨orient a.left a.right h a.assigned.1 span,a.left.first,a.right.last⟩
  · rw [show v.fromRight=true by simp [fromRight,h]]
    have adj : Adjacent (upperVertices (I.right.toFinset∪I.left.toFinset : Finset Point))
        v.bridge.1.point v.bridge.2.point := by rw [Finset.union_comm]; exact a.assigned.1
    exact ⟨orient a.right a.left h adj span,a.right.first,a.left.last⟩

theorem Shared.point (a : Shared I t) (ok : I.Legal) {d : Bool} {c : Cell}
    (m : c∈t.source d) : c.point∈(I.side d).toFinset := by
  have eq : (t.source d).map Cell.point=I.side d := by
    cases d
    · exact a.left.trans ok.1.symm
    · exact a.right.trans ok.2.symm
  exact List.mem_toFinset.mpr (eq ▸ List.mem_map_of_mem (f:=Cell.point) m)

theorem Shared.identified (a : Shared I t) (ok : I.Legal) (ex : exclusive I) {d : Bool} {c : Cell}
    (m : c∈t.visible) (where_ : c.point∈(I.side d).toFinset) : c∈t.source d := by
  have seen := a.aliasing c m
  cases d
  · exact seen.resolve_right (fun h => Finset.disjoint_left.mp ex where_ (a.point ok (d:=true) h))
  · exact seen.resolve_left (fun h => Finset.disjoint_left.mp ex (a.point ok (d:=false) h) where_)

end Matching

end Startup

end DCH.Merger.Physical.PaperReplace

module

public import DCH.Merger.Machine.ReplaceDirectCandidateSide
public import DCH.Merger.Machine.ReplaceSymbolicStamped
public import DCH.Merger.Machine.ScanPivotEmit

import Mathlib.Tactic

/-! A bordered replacement carries both reads of its source splice.
The measured decoder selects the branch and the measured candidate
packet is linked into that branch's successor. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}
namespace Online.Search
open Tie (Payload)
variable {s : Setting} {D : Finset Payload} {j : Journal}
  {X : Finset Point} {w : Model I d X} {a : Active I} {img : SourceImage Y}
  {reuse : Point → Option ℕ} {csp : ℕ}

/-- The two reads share the exact source heap. The result index can
change when the padded inputs are rewritten, hence the heterogeneous
equality of the complete returned records. -/
def GateReceipt (w : Model I d X) (p : Point) (L : List Point) (reuse : Point → Option ℕ)
    (csp : ℕ) (r : CallResult (Model Y d X)) (clock : ℕ) : Prop :=
  ∃lo hi t m tag,∃inner : CallResult (Model (I.replace d p L) d X),
    Preview w p lo hi L reuse t m tag ∧ Follow w p lo hi L reuse csp tag inner ∧
    CandidateRead.Stored w.other r.state.other (cells d w.source.A w.source.B)
      (cells d r.state.source.A r.state.source.B) (headers w.source.l w.source.r d) m lo p hi L ∧
    HEq r (w.finish (w.loc p) L reuse inner) ∧
    r.time=inner.time+w.setup (w.loc p) L reuse ∧
    clock=(w.gate m (w.loc p)).time ∧
    (CandidateRead.issue m L).time=22*L.length+56 ∧
    clock+(CandidateRead.issue m L).time+96 ≤ inner.time

theorem receipt {r : CallResult (Model Y d X)}
    (path : CandidateRead.Path w p L reuse csp r) :
    ∃clock,GateReceipt w p L reuse csp r clock := by
  cases path with
  | run test next stored cost =>
    exact ⟨_,_,_,_,_,_,_,test,next,stored,HEq.rfl,rfl,rfl,stored.time,cost⟩

theorem GateReceipt.cost {r : CallResult (Model Y d X)} {clock : ℕ}
    (h : GateReceipt w p L reuse csp r clock) :
    clock≤656 ∧ clock+22*L.length+152≤r.time := by
  obtain ⟨_,_,_,_,_,_,test,_,_,_,time,price,packet,bill⟩ := h
  exact ⟨price.trans_le test.cost,by omega⟩

def Issued (s : Setting) (b : Bordered.State s.inner) (d : Bool) (id : ℕ) (p : Point)
    (L : List Point) (out : CallResult (Bordered.State s.inner)) (clock : ℕ) :=
  ∃ (Y : Inputs) (X : Finset Point) (v : Model (s.inner.pad b.inputs) d X)
    (ticks : ℕ) (raw : CallResult (Model (s.inner.pad Y) d X)),
    Select b.store d v ticks ∧ ticks≤17 ∧ v.source=b.store.source ∧ v.loc p=id ∧
    v.Step id L (fun _ => none) 125 raw ∧
    out=Bordered.finish Y (combine b.store ticks raw) ∧
    GateReceipt v p L (fun _ => none) 125 raw clock

theorem Issued.cost {b : Bordered.State s.inner} {id clock : ℕ}
    {out : CallResult (Bordered.State s.inner)} (issued : Issued s b d id p L out clock) :
    clock≤656 ∧ clock+22*L.length+152≤out.time := by
  obtain ⟨_,_,_,ticks,raw,_,_,_,_,_,rfl,h⟩ := issued
  obtain ⟨bound,charged⟩ := h.cost
  refine ⟨bound,?_⟩
  change _ ≤ ticks+raw.time+8
  omega

theorem issued {b : Bordered.State s.inner} {loc : LocatorTable}
    {out : CallResult (Bordered.State s.inner)}
    (valid : Bordered.rep b I loc) (legal : LegalReplace (s.inner.pad I) d p L) (gone : p∉L)
    (run : (Bordered.ops s.inner).replace b d (loc.locate p) L out) :
    ∃clock,Issued s b d (loc.locate p) p L out clock := by
  obtain ⟨rfl,ok,rfl⟩ := valid
  obtain ⟨Y,raw,trace,rfl⟩ := run
  cases trace with
  | @run X v ticks r select step =>
    obtain ⟨active,source,same,_,bound⟩ := select.correct ok
    have selected : v.Step (v.loc p) L (fun _ => none) 125 r := by rw [same];exact step
    obtain ⟨clock,paid⟩ := receipt (selected.decoded active legal gone)
    exact ⟨clock,Y,X,v,ticks,r,select,bound,source,congrFun same p,step,rfl,paid⟩

end Online.Search

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace

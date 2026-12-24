module

public import DCH.Merger.Machine.ReplaceDeltaReturn
public import DCH.Merger.Machine.ReplaceLostPayload
import Mathlib.Tactic

/-! A public crossing request uses the marker on the interleaved list. A miss allocates one event record. The four facing shell pointers come directly from the proposal. A hit needs no private owner lookup. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

open Cslib.Algorithms.Lean
namespace Difference
variable {i j : ℕ} {f : Fin 9} {h k : Storage} {xs ys zs : List ℕ} {s t : Mem}

variable {p : Proposal} {q : Point} {side : Bool} {o : Option ℕ} {pick : MarkerReader}


def acquireId (s : Mem) (x : Support) : Option ℕ → TimeM ℕ (Mem × ℕ)
  | some i => do TimeM.tick 2; return (s,i)
  | none => do
    TimeM.tick 12
    let row := eventData (.ptr x.a) (.ptr x.b) (.ptr x.c) (.ptr x.d)
      (.scalar x.num) (.scalar x.den) .nil
    return (⟨s.reg,s.heap.insert (fresh s) row⟩,fresh s)

theorem allocated_event (s : Mem) (x : Support) :
    let r := (acquireId s x none).ret
    Allocated s.heap r.1.heap [r.2] ∧ x.Written r.1.heap r.2 := by
  simp only [acquireId,TimeM.ret_bind,TimeM.ret_pure]
  refine ⟨.push .nil _ _ (fresh_unused s),?_⟩
  constructor <;> simp [FingerTree.Code.read,eventData]

abbrev Answer := ℕ × ReversePatch.Spine.FaceData

inductive Request (pick : MarkerReader) (side : Bool) (s : Mem) (z : Shells) :
    Mem → Answer → ℕ → Prop where
  | send {x : Support} {o : Option ℕ} {data}
      (measure : z.Measured s x)
      (search : (pick x.num x.den).ret=some o)
      (copy : (CrossingFields.grab s.heap side z).ret=some data) :
      Request pick side s z (acquireId s x o).ret.1 ((acquireId s x o).ret.2,data)
        (measureCost+(pick x.num x.den).time+(CrossingFields.grab s.heap side z).time+ (acquireId s x o).time+6)

structure Pending (h : Storage) (pick : MarkerReader) (q : Point) (p : Proposal) (o : Option ℕ) : Prop where
  hit : p.edges.Meets q.1
  cells : ∀i,HasPayload h (p.cells i)
  prior : ∀j∈o,Column h (j,q.1)
  lookup : (pick p.edges.num p.edges.denom).ret=some o
  bound : (pick p.edges.num p.edges.denom).time≤379

structure Issued (h : Storage) (q : Point) (p : Proposal) (o : Option ℕ) (i : ℕ) : Prop where
  column : Column h (i,q.1)
  kept : ∀j∈o,i=j
  added : o=none → (supportOf p).Written h i

def issue (o : Option ℕ) (i : ℕ) := if o.isSome then [] else [i]

theorem Pending.lift (ok : Pending h pick q p o) (alloc : Allocated h k xs) :
    Pending k pick q p o :=
  ⟨ok.hit,fun i => payload_lift alloc (ok.cells i),fun i m => lift_column alloc (ok.prior i m),ok.lookup,ok.bound⟩

theorem Issued.lift (ok : Issued h q p o i) (alloc : Allocated h k xs) :
    Issued k q p o i :=
  ⟨lift_column alloc ok.column,ok.kept,fun e => (ok.added e).allocated alloc⟩

theorem request (s : Mem) (side : Bool) (ok : Pending s.heap pick q p o) :
    ∃t i time, Request pick side s (shells p) t (i,CrossingFields.ofProposal side p) time ∧
      time≤measureCost+439 ∧ Allocated s.heap t.heap (issue o i) ∧ Issued t.heap q p o i := by
  have seen := measure_support p s ok.cells
  obtain ⟨copied,cost⟩ := CrossingFields.grabbed ok.cells side
  have run := Request.send seen ok.lookup copied
  have small := ok.bound
  change (pick (supportOf p).num (supportOf p).den).time≤379 at small
  refine ⟨_,_,_,run,?_,?_⟩
  · rw [cost]
    have fee : (acquireId s (supportOf p) o).time≤12 := by cases o <;> simp [acquireId]
    omega
  · cases o with
    | some i => exact ⟨.nil,ok.prior i rfl,fun _ m => Option.some.inj m,by simp⟩
    | none =>
      obtain ⟨al,data⟩ := allocated_event s (supportOf p)
      obtain ⟨pos,eq⟩ := p.edges.homogeneous ok.hit
      exact ⟨al,(data.column pos eq).1,by simp,fun _ => data⟩

end Difference

end DCH.Merger.Physical.PaperReplace

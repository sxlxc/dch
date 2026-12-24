module

public import DCH.Merger.Machine.ReplaceRetireCapacity

/-! A stored cabinet has a bounded heap and constant-size pointers on each live finite event. Access to the release streams comes from the crossing machine and the commit operation on the same repair. -/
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


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {X : Finset Point}


namespace Reclaim
variable {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {index : FieldsAt} {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}
  {lost : List Row} {issued : List Bundle}

structure Ready (f : Cabinet I d X) (index : FieldsAt) : Prop where
  valid : f.Valid
  fit : Fits f
  fields : Indexed I f.arc.owners f.arc.faces index

def cleaned (f : Cabinet I d X) (index : FieldsAt) (lost : List Row) (issued : List Bundle) :
    Cabinet I d X :=
  {f with image:={f.image with heap:=(clean f.image.heap index lost issued).ret.1}}

theorem cleaned_eq (f : Cabinet I d X) (index : FieldsAt) (lost : List Row) (issued : List Bundle) :
    cleaned f index lost issued=release f (releases index lost issued) := by
  unfold cleaned release
  rw [(clean_spec ..).1]

def charge (f : Cabinet I d X) (csp : ℕ) :=
  f.phi csp+214*f.arc.reserve csp

def Closed (f : Cabinet I d X) (index : FieldsAt) (lost : List Row) (issued : List Bundle) : Prop :=
  Ready (cleaned f index lost issued) (clean f.image.heap index lost issued).ret.2 ∧
    (releases index lost issued).Nodup ∧ (∀i∈releases index lost issued,i∈f.image.heap.keys)

/-- The released rows are exactly those streamed by the two traversals of
this repair patch. All heap and register witnesses are fixed by the trace. -/
def Captured (tr : Cabinet.Trace f₀ p L) (lost : List Row) (issued : List Bundle) : Prop :=
  let x := tr.opened
  let u := f₀.slab tr.view
  ∃record : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) tr.repair.slice.edit,
    record.Valid x.post x.v u.start u.rows u.selected u.owners u.faces x.room f₀.image.dir f₀.image.addr
      tr.repair.res.state.heap ∧
    tr.arc.owners=publishedPairs I u.owners record.items ∧ tr.arc.faces=record.plan.nextFaces ∧
    issued=(EqualityIndex.interior tr.repair.slice.edit.window.live).map (fun q => (record.items q).out) ∧
    ∃(z : Mem) (batch : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) tr.repair.slice.edit z)
      (k : Mem),∃born es' dest now next,
      FinalRows record x.post x.v u.start u.rows u.selected u.owners u.faces x.room f₀.image.dir
        f₀.image.addr tr.repair.res.state.heap batch k lost born es' dest now next

theorem recovered (run : tr.Runs handle lo hi reuse csp) :
    tr.repair.Recovered tr.arc.owners tr.arc.faces := by
  obtain ⟨_,_,⟨a,link,_,_,same⟩,_⟩ := run.joined
  rw [same]
  exact link.2.2.2.2.2.2.2.2.2.2.1

end Reclaim

end DCH.Merger.Physical.PaperReplace

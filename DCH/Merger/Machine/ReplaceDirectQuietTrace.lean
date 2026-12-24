module

public import DCH.Merger.Machine.ReplaceDirectQuietBudget

import Mathlib.Tactic

/-! A no-contact call shares both slot lists, the edge labels and the cache. Only the source splice, the public program, the candidate window and the port edits execute. -/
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


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open ClipAccess
variable {X Y : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
local notation "changes_" => LegalReplace I d p L
local notation "editIn_" => Model.Interior w p lo hi
local notation "contactIn_" => Model.Contact w lo hi
local notation "bases_" => basesOf (SourceImage.A (Model.source w)) (SourceImage.B (Model.source w))

variable {witness : Interpretation v}
local notation "slab_" => Interpretation.slab witness
local notation "data_" => Interpretation.storage witness
local notation "path_" => Interpretation.guide witness
local notation "interprets_" => Interpretation.Valid witness

structure QuietData (State : Type) (v : Model I d S) (p : Point) (L : List Point) (lo hi : Point) where
  entry : Interpretation v
  start : Opened v.source entry.slab p L
  edit : SourceFace.Blank start.post.view (I.side d).toFinset ((I.replace d p L).side d).toFinset
    v.G v.moving.store.ranges lo hi
  back : Opposite (K:=v.K) start.next (edit.sites v.arc.main).bands
  call : CallResult State
  image : SourceImage (I.replace d p L)

abbrev QuietTrace (v : Model I d S) := QuietData (BlankState d) v

namespace QuietTrace
variable (q : QuietTrace v p L lo hi)

def next : Model (J) d S :=
  ⟨q.image,v.table,q.start.next,v.G,v.K,
    ⟨q.edit.site v.arc.low,q.edit.site v.arc.high,q.edit.sites v.arc.main,q.back⟩,
    ⟨v.moving.store,v.moving.tags,(q.start.clearBlank v.moving.ports).ret⟩,v.fixed,
    v.links,v.pins,v.markers,v.cache⟩

def time := q.call.time+Cabinet.blankExtra q.start v.moving.ports v.moving.store.edge+128

def result : CallResult (Model (J) d S) :=
  ⟨q.next,q.call.output,q.time,peak v.size q.next.size (openPeak v.source.heap L.length)
    q.call.peak q.time L.length q.call.output.length⟩

structure Runs (handle : ℕ) (reuse : Point → Option ℕ) : Prop where
  views : q.entry.Valid
  splice : SourceRun v.source.heap d handle L reuse q.start.t q.start.v
  left : q.start.v.reg 7=.ptr q.start.leftCell.addr
  right : q.start.v.reg 8=.ptr q.start.rightCell.addr
  empty : (q.start.localRead v.moving.ports v.moving.store.edge).ret=none
  candidates : CandidateWindow.Edit v.other q.start.post.view lo hi q.start.next (22*L.length+56)
  bits : ∃g∈v.moving.store.ranges,∀a∈(SourceFace.Blank.mark L).1,
    a.2=true ∧ (MarkedVertex.mk a.1 (some g.cut)).Valid v.G
  renew : q.edit.SameBack v.arc.rev q.back
  bridge : blankExec v.source.heap d handle L reuse q.call
  heap : q.image.heap=q.call.state.heap
  cells : ∀g,cells g q.image.A q.image.B=q.start.post.chain g

end QuietTrace

inductive QuietCall (I : Inputs) (d : Bool) (p : Point) (L : List Point)
    (handle : ℕ) (lo hi : Point) (reuse : Point → Option ℕ) (csp : ℕ) :
    {X : Finset Point} → Model I d X → CallResult (Model (I.replace d p L) d X) → Prop where
  | run {v : Model I d (I.side (!d)).toFinset} (q : QuietTrace v p L lo hi)
      (steps : q.Runs handle reuse) (source : Open q.start handle lo hi reuse)
      (bridge : QuietFrame q.start q.image q.call csp) : QuietCall I d p L handle lo hi reuse csp v q.result

end Direct

end DCH.Merger.Physical.PaperReplace

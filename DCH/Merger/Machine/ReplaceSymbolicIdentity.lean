module

public import DCH.Merger.Machine.ReplaceSymbolicPadded
public import DCH.Merger.Machine.ReplaceSymbolicInjective

import Mathlib.Tactic

/-! A physical source cell in the charged search uses the base stamped by the merger. Its tag is determined by that base, for either priority of a shared point. -/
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

variable {u : Labelled.Core s.inner} {H : Finset Point} {loc : LocatorTable}
  {k : ℕ} {m z : Heap} {r : Tie.Mark} {q : Cell} {g : Bool}

theorem Mirrors.identify {t : Payload} {h : Storage} (rep : Mirrors m h D s)
    (scope : D⊆palette s.domain) (pay : HasPayload h q)
    (here : q.point∈D.image (point s)) (tag : t∈palette s.domain) (val : point s t=q.point) :
    label m q.base=t ∧ fetch m q.addr=t := by
  obtain ⟨mem,view⟩ := rep.payload q pay here
  have eq : fetch m q.addr=t :=
    unique_payload (s:=s) (Finset.Subset.refl s.domain) (scope mem) tag (view.trans val.symm)
  refine ⟨?_,eq⟩
  rw [fetch,rep.link _ _ _ pay.1] at eq
  exact eq

theorem Recorded.position (log : Recorded I p u.raw.store.source j)
    (stored : Labelled.Stored s.code u Y H loc) (mem : r∈Tie.marks Y H) :
    ∃c∈j.C.xs r.side,c.point=s.code.send r ∧ u.fields c.base=r ∧
      HasPayload j.start.heap c ∧ c.point∈(s.inner.pad u.raw.inputs).points := by
  have valid := stored.ready.2.1
  obtain ⟨_,state⟩ := (show u.raw.store.model.Valid from valid).bridge.ready
  have src := Bordered.padded s.inner (Labelled.marked mem s.code)
  rw [←stored.ready.1] at src
  obtain ⟨c,hc,eq⟩ := state.find src
  have here : c∈j.C.xs r.side := by rw [←log.cells]; exact hc
  have addr : u.raw.base r.side c.point=c.base := state.base_id hc
  refine ⟨c,here,eq,?_,Chain.hasPayload (log.history.opened.scene.sources _).cells here,?_⟩
  · rw [←addr,eq]; exact stored.tags r mem
  · rw [eq];exact Tie.side_in src

end Online.Search

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace

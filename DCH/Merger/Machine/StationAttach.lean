module

public import DCH.Merger.Machine.StationRef
import Mathlib.Tactic

/-! Consume the same right-hand packet references and ordered replies as the guard publisher. Each step pays for unpacking the record, the support computation, the seed and one output allocation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Historical GuardIndex Cslib.Algorithms.Lean
open scoped Classical


namespace Stations

variable {book out : StationStore} {i j k : ℕ}

open Overlay
variable {S T V : Finset Point} {G H : Finset Shortcut} {tab : CandidateTable S}
  {a b c : SiteEnd S T G} {site : Sites tab a b} {v : StationSeed}
  {x y : SiteKey} {ks : List SiteKey}

variable {n n' : Names} {pre tail : List SiteKey} {vs : List Stamp}

variable {xs : List Cell} {sel : Point → ℕ} {u w : Cell} {heap : Storage}
  {d : Bool} {src : Bool → List Cell} {proposal : Proposal} {pt : Point}

variable {idx : Seeds} {z : PhaseRef} {reply : Option Reply} {port : EndPort}

variable {encode : SiteEnd S T G → PhaseRef} {answer : SiteEnd S T G → Option Reply}
  {packets : List SourcePacket} {replies : List Reply}

def nextStamp (idx : Seeds) (heap : Storage) (book : StationStore) (d : Bool)
    (b : SourcePacket) (rs : List Reply) : Option (Stamp × List Reply) := do
  let z ← b.stop
  let (port,tail) ← z.take d rs
  let v ← idx.seed heap book d z
  return (⟨address port,v,port⟩,tail)

def stamps (idx : Seeds) (heap : Storage) (book : StationStore) (d : Bool) :
    List SourcePacket → List Reply → TimeM ℕ (Option (List Stamp))
  | [],rs => do
    TimeM.tick 3
    pure (match rs with | [] => some [] | _ => none)
  | b::bs,rs => do
    TimeM.tick 160
    match nextStamp idx heap book d b rs with
    | none => pure none
    | some (w,tail) =>
      let after_ ← stamps idx heap book d bs tail
      pure (after_.map (w::·))

theorem stamp_one (cell : Historical.Cell tab a b) (rs : List Reply)
    (held : ∃v,idx.seed heap book d (encode b)=some v ∧ Fits S v (ownerKey b))
    (right : Supplied d (encode b) reply (n.port b)) :
    ∃w,nextStamp idx heap book d (packetBand encode cell.band) (reply.toList++rs)=some (w,rs) ∧
      Ready S n (ownerKey b) w := by
  obtain ⟨v,seed,fit⟩ := held
  have end_ : SourcePacket.stop (packetBand encode cell.band)=some (encode b) := by cases cell <;> rfl
  refine ⟨⟨address (n.port b),v,n.port b⟩,?_,?_,(n.data_eq b).symm,fit⟩
  · simp [nextStamp,end_,right rs,seed]
  · exact congrArg address (n.data_eq b).symm

theorem stamp_tail (w : Sites tab a b)
    (held : ∀e∈w.records,∃v,idx.seed heap book d (encode e)=some v ∧ Fits S v (ownerKey e))
    (port_ : ∀e∈w.records,Supplied d (encode e) (answer e) (n.port e)) :
    let call := stamps idx heap book d (w.bands.map (packetBand encode)) (w.records.filterMap answer)
    (∃vs,call.ret=some vs ∧ Aligned S n (w.records.map ownerKey) vs) ∧
    call.time=160*w.records.length+3 := by
  induction w with
  | done => exact ⟨⟨[],rfl,List.Forall₂.nil⟩,rfl⟩
  | @step a b c cell tail ih =>
    obtain ⟨v,one,ok⟩ := stamp_one cell (tail.records.filterMap answer) (held b List.mem_cons_self)
      (port_ b List.mem_cons_self)
    obtain ⟨⟨vs,rows,aligned⟩,paid⟩ :=
      ih (fun e m => held e (.tail _ m)) (fun e m => port_ e (.tail _ m))
    have eq : (b::tail.records).filterMap answer=(answer b).toList++tail.records.filterMap answer := by
      rw [List.filterMap_cons]
      cases answer b <;> rfl
    simp only [Sites.bands,Sites.records,List.map_cons,List.length_cons,eq,stamps,TimeM.ret_bind,
      TimeM.time_bind,TimeM.time_tick,TimeM.ret_pure,TimeM.time_pure,one,rows,paid]
    exact ⟨⟨v::vs,rfl,List.Forall₂.cons ok aligned⟩,by omega⟩

end Stations

end DCH.Merger.Physical.PaperReplace

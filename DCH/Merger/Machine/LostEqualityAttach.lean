module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.Machine.LostEqualitySourcePackets

/-! Consume the callback replies once from left to right. For
a reversed band the preceding reply is the left face, including the
saved face at the lower bound. A missing or unused reply is a fault. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Cslib.Algorithms.Lean
open CertificateDifference (Proposal)
open scoped Classical

variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Bnd" => SiteBand S T G
local notation "EdgeEq" => EdgeEquality S T G
local notation "End" => SiteEnd S T G

abbrev Reply := OwnerPair × ℕ

def Reply.port (side : Bool) (p : Reply) : EndPort :=
  ⟨p.1.cell side,.ptr p.1.publicId,.ptr p.2⟩

def PhaseRef.take (side : Bool) : PhaseRef → List Reply → Option (EndPort × List Reply)
  | .known v,rest => some (v,rest)
  | .crossing _,v::vs => some (Reply.port side v,vs)
  | .crossing _,[] => none

def SourcePacket.applyPort (side : Bool) (left : EndPort) (b : SourcePacket) (rs : List Reply) :
    Option (GuardArgs × EndPort × List Reply) := do
  let what ← b.stop
  let (right,rest) ← what.take side rs
  let args ← (match b with
    | .forward .. => PortBand.args (.forward left right)
    | .reverse .. => PortBand.args (.reverse (some left) (some right)))
  return (args,right,rest)

/-- The charged step follows the packet and reply links, checks the
tags, loads the chosen guard and face and writes one argument record
and list cell. It includes a saved recursive frame and its return. -/
def attach (side : Bool) : EndPort → List SourcePacket → List Reply → TimeM ℕ (Option (List GuardArgs))
  | _,[],rest => do
    TimeM.tick 2
    pure (match rest with | [] => some [] | _ => none)
  | start,b::bs,rs => do
    TimeM.tick 20
    match b.applyPort side start rs with
    | none => pure none
    | some (job,next,tail) =>
      let later ← attach side next bs tail
      pure (later.map (job::·))

def Supplied (side : Bool) (src : PhaseRef) (answer : Option Reply) (dest : EndPort) :=
  ∀rest,src.take side (answer.toList++rest)=some (dest,rest)

variable (side : Bool) (encode : SiteEnd S T G → PhaseRef) (answer : SiteEnd S T G → Option Reply)
  (owner : SiteKey→ℕ) (pub faces : Point→EndRow)

local notation "pack" => packetBand encode
local notation "dest" => endPort owner pub faces

theorem apply_reply {a b : End} (cell : Historical.Cell table a b) (rs : List Reply)
    (right : Supplied side (encode b) (answer b) (dest b)) :
    SourcePacket.applyPort side (dest a) (pack cell.band) ((answer b).toList++rs)=
      some (Draft.args owner pub (draftOf faces cell),dest b,rs) := by
  have end_ : SourcePacket.stop (pack cell.band)=some (encode b) := by cases cell <;> rfl
  simp [SourcePacket.applyPort,end_,right rs]
  cases cell <;> rfl

theorem attach_replies {a b : End} (ss : Sites table a b)
    (ready : ∀z∈ss.records,Supplied side (encode z) (answer z) (dest z)) :
    let run := attach side (dest a) (ss.bands.map pack) (ss.records.filterMap answer)
    run.ret=some ((drafts faces ss).map (Draft.args owner pub)) ∧ run.time=20*ss.records.length+2 := by
  induction ss with
  | done => exact ⟨rfl,rfl⟩
  | @step a b c cell rest ih =>
    have job := apply_reply side encode answer owner pub faces cell (rest.records.filterMap answer)
      (ready b List.mem_cons_self)
    obtain ⟨out,cost⟩ := ih (fun z m => ready z (.tail _ m))
    have step : (b::rest.records).filterMap answer=(answer b).toList++rest.records.filterMap answer := by
      rw [List.filterMap_cons];cases answer b <;> rfl
    simp only [Sites.bands,Sites.records,List.map_cons,step,attach,TimeM.ret_bind,TimeM.time_bind,
      TimeM.time_tick,TimeM.ret_pure,TimeM.time_pure,job,out,cost,List.length_cons,drafts]
    exact ⟨rfl,by omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex

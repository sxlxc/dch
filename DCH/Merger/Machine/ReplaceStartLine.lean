module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartStamp

/-! Build the entire station list. The first pass visits each reached
endpoint once and consumes at most one crossing record at each visit.
The second pass writes the station payloads and both neighbor links. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Exchange Seeding Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Startup

variable {G K : Finset Shortcut} {tab : CandidateTable (I.side (!d)).toFinset}
  {other : CandidateTable (I.side d).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {s : Sites tab a b} {r : Opposite (K:=K) other s.bands}
local notation "N" => I.left.length+I.right.length

open Source

open CreateShortcuts ClipAccess
namespace Install
variable {A B : List Point} {ha : A=UpperChain A.toFinset} {b : Directional A B ha}
  {xs : List Physical.Cell}

variable {w : Stage I d}

open Stations Catalog
variable {src : List Physical.Cell} {U : Finset Point} {idx : Seeds} {sel : Point → ℕ}
  {z : Point} {x y : Physical.Cell}
variable {n : Names} {rs : List Catalog.Record} {ks : List SiteKey}


def prepareStamps (idx : Seeds) (d : Bool) :
    List EndPort → List Catalog.Record → TimeM ℕ (List Stations.Stamp)
  | [],_ => do
    TimeM.tick 1
    pure []
  | p::ps,rs => do
    TimeM.tick 30
    let some (v,rest) := step idx d p rs | pure []
    let more ← prepareStamps idx d ps rest
    pure (v::more)

theorem aligned
    (pts : src.map Physical.Cell.point=UpperChain U) (good : idx.Valid src U sel)
    (names : ∀q,n.owner (.inl q)=sel q) (known : SelectedAt U ks)
    (al : rs.map Catalog.Record.point=ks.filterMap crossingOf)
    (rows : Accompanies src U d rs) :
    let call := prepareStamps idx d (ks.map n.dataFor) rs
    Stations.Aligned U n ks call.ret ∧ call.time=30*ks.length+1 := by
  induction ks generalizing rs with
  | nil => exact ⟨.nil,rfl⟩
  | cons k ks ih =>
    obtain ⟨v,rest,found,ready,tail,later⟩ := advance pts good names known al rows
    obtain ⟨next,work⟩ := ih (fun q m => known q (List.mem_cons_of_mem _ m)) tail later
    simp only [List.map_cons,prepareStamps,found,TimeM.ret_bind,TimeM.time_bind,
      TimeM.ret_pure,TimeM.time_pure,TimeM.time_tick,List.length_cons]
    exact ⟨.cons ready next,by omega⟩

def link (idx : Seeds) (d : Bool) (ps : List EndPort) (rs : List Catalog.Record) :
    TimeM ℕ StationStore := do
  let vs ← prepareStamps idx d ps rs
  Stations.write (fun _ => none) vs

theorem linked
    (pts : src.map Physical.Cell.point=UpperChain U) (good : idx.Valid src U sel)
    (names : ∀q,n.owner (.inl q)=sel q) (known : SelectedAt U ks)
    (al : rs.map Catalog.Record.point=ks.filterMap crossingOf)
    (rows : Accompanies src U d rs) (nd : (ks.map n.id).Nodup) :
    let call := link idx d (ks.map n.dataFor) rs
    Stations.Line U call.ret n ks ∧ call.time=46*ks.length+6 := by
  obtain ⟨ok,spent⟩ := aligned pts good names known al rows
  rw [←ok.addresses] at nd
  obtain ⟨stored,price⟩ := Stations.write_correct (fun _ => none) nd
  have length := List.Forall₂.length_eq ok
  dsimp only
  rw [link,TimeM.ret_bind,TimeM.time_bind,spent,price,←length]
  exact ⟨⟨ok.rows stored.rows,by rw [←ok.addresses];exact stored.walk⟩,by omega⟩

end Install

end Startup

end DCH.Merger.Physical.PaperReplace

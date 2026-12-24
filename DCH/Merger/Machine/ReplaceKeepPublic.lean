module

public import DCH.Merger.Machine.ReplaceKeepRooms

/-! The finite event table, ray table, support partners and bridge representation survive deletion of private archive rows. -/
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


namespace Reclaim
variable {h k : Storage} {dead : List ℕ} {i j : ℕ}
  {root l r dir : ℕ} {A B : List Cell} {es : List Item} {room : Point→Bool→ℕ}
  {addr : Tagged→ℕ} {old : Ray→Option RayRow} {atlas : Atlas I (fun g => cells g A B)}
  {reg : Fin 10→Word}
local notation "sourceRows" => footprint root l r A B es
local notation "represented" => BridgeImage h I root l r A B es room dir addr old atlas
local notation "saved" id:max => ArchiveRow h I (footprint root l r A B es) room dir addr id

local notation "oldTable" => SharedHandle.Creation.Ready (Memory.mk reg h) I root l r A B es
local notation "newTable" => SharedHandle.Creation.Ready (Memory.mk reg k) I root l r A B es
variable {slots : Bool→Point→Bool→Option ℕ}

local notation "retain" => Public h k I root l r A B es room dir addr

theorem Keeps.partner (e : Keeps h k i) {loc U W g z}
    (link : NativePartners.Linked h loc U W g i z) : NativePartners.Linked k loc U W g i z := by
  obtain ⟨a,b,adj,mixed,span,x,y⟩ := link
  exact ⟨a,b,adj,mixed,span,(e.word 2).trans x,(e.word 3).trans y⟩

theorem Keeps.column (e : Keeps h k i) {a : ℝ} (data : Column h (i,a)) : Column k (i,a) := by
  obtain ⟨n,pos,num,den⟩ := data
  exact ⟨n,pos,(e.word 0).trans num,(e.word 7).trans den⟩

theorem Public.events (keep : retain) (rep : represented)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    EventArchive k I root dir (fun g => cells g A B) (locate es) room addr old sourceRows := by
  obtain ⟨_,tab⟩ := rep.ready
  have f := rep.events.finite
  have a := rep.events.rays
  have ray (i : Ray) (e : RayRow) (m : e∈old i) : Keeps h k e.addr := by
    rw [a.names i e m]
    exact keep.event _ ((issued_iff tab.legal gp ex i.2 e).mpr
      ⟨i.1,(a.correct i).symm.trans (by rw [show old i=some e from m];rfl)⟩)
  refine ⟨⟨f.unique,f.index.frame (fun q m _ => (keep.slot _ m false).word _),f.distinct,
      fun z m t => (keep.event z m).column (f.column z m t),
      fun z m t => (keep.event z m).partner (f.partner z m t),f.privateSources,f.privateRooms⟩,
    ⟨(keep.src.entry.word 0).trans a.master,fun i => (keep.master.word _).trans (a.cache i),
      fun i => (keep.master.word _).trans (a.table i),?_,a.correct,a.names,
      fun i e m => (ray i e m).partner (a.partners i e m),
      a.reserved,a.private_,a.privateSources,a.privateRooms⟩⟩
  intro i e m
  obtain ⟨v,at_,x,y,den⟩ := a.stamps _ _ m
  have eq := ray _ _ m
  exact ⟨v,at_,(eq.word 0).trans x,(eq.word 1).trans y,(eq.word 7).trans den⟩

theorem Public.bridge (keep : retain) (rep : represented)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    BridgeImage k I root l r A B es room dir addr old atlas := by
  obtain ⟨regs,tab⟩ := rep.ready
  exact ⟨⟨regs,keep.src.ready tab⟩,keep.arcs rep,rep.private_,rep.unique,keep.events rep gp ex,
    keep.incoming rep,keep.hidden rep,keep.shown rep⟩

end Reclaim

end DCH.Merger.Physical.PaperReplace

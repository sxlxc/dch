module

public import DCH.Merger.Machine.StationAttach
public import DCH.Merger.Machine.StationWindow
import Mathlib.Tactic

/-! The station update consumes the existing request list and crossing replies. It preserves the two links into the unchanged part of the line. -/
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

def install (idx : Seeds) (heap : Storage) (book : StationStore) (d : Bool)
    (low : EndPort) (packets : List SourcePacket) (replies : List Reply) : TimeM ℕ StationStore := do
  let vs ← stamps idx heap book d packets replies
  TimeM.tick 16
  let some vs := vs | pure book
  let some head := idx.seed heap book d (.known low) | pure book
  write book (⟨address low,head,low⟩::vs)

def renew (idx : Seeds) (heap : Storage) (book : StationStore) (d : Bool)
    (src : SourceStream) (replies : List Reply) : TimeM ℕ StationStore := do
  let req ← src.gather
  TimeM.tick 3
  let some req := req | pure book
  install idx heap book d req.low req.list replies

variable {f g p q : SiteEnd S V G} {whole : Sites tab f g} {part : whole.Local p q}
  {len : ℕ} {patch : ArchivePatch part site len}

theorem install_correct (patch : ArchivePatch part site len)
    (saved : StationLine book n.atSite n.port whole)
    (agree : ∀k,k∈keys patch.old.front ∨ k∈keys patch.old.back → n'.dataFor k=n.dataFor k)
    (nd : ((keys site).map n'.id).Nodup) (low : encode patch.low=.known (n'.port patch.low))
    (held : ∀e∈patch.low::patch.window.live.records,∃v,idx.seed heap book d (encode e)=some v ∧ Fits S v (ownerKey e))
    (port_ : ∀e∈patch.window.live.records,Supplied d (encode e) (answer e) (n'.port e)) :
    let call := install idx heap book d (n'.port patch.low)
      (patch.window.live.bands.map (packetBand encode)) (patch.window.live.records.filterMap answer)
    StationLine call.ret n'.atSite n'.port site ∧ call.time=176*patch.window.live.records.length+40 := by
  obtain ⟨v,seed,fit⟩ := held patch.low List.mem_cons_self
  rw [low] at seed
  obtain ⟨⟨vs,found,aligned⟩,paid⟩ := stamp_tail patch.window.live
    (fun e m => held e (List.mem_cons_of_mem _ m)) port_
  let first : Stamp := ⟨address (n'.port patch.low),v,n'.port patch.low⟩
  have ready : Ready S n' (ownerKey patch.low) first :=
    ⟨congrArg address (n'.data_eq _).symm,(n'.data_eq _).symm,fit⟩
  obtain ⟨ok,total⟩ := station_splice patch saved agree nd (List.Forall₂.cons ready aligned)
  simp only [install,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,found,seed,paid]
  exact ⟨ok,by unfold first at total;omega⟩

end Stations

end DCH.Merger.Physical.PaperReplace

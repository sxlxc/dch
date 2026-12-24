module

public import DCH.Merger.GuardLandingWings
public import DCH.Merger.GuardLandingSplit
public import DCH.Merger.CreateMarkerArchives
public import DCH.Merger.CreateRetainSite
public import DCH.Merger.GuardLanding
public import DCH.Merger.Machine.StationPinJoin
public import DCH.Merger.Machine.StationPinBand
import Mathlib.Tactic

/-! Install the guide on the new labelled strip. The join pays for precisely its local station and clipped rows. No exterior station scan occurs. -/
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

variable {p q r : SiteEnd S T G} {part : site.Local p q} {n : Names}
  {g : Bool} {h : ℝ} {fuel : ℕ} {es : List (SiteEnd S T G)}
local notation "End" => SiteEnd S T G

variable {data : Exits}
local notation "holds" => StationLine book (Names.atSite n) (Names.port n)

open Set
variable {pins : Point → ℕ} {ps : List Point} {rows : List MarkerRead.Row}

variable {ms : List StationMark} {cur : StationMark} {z : Point}

variable {f j' e : SiteEnd S V H} {prev : Sites tab f j'} {n' : Names}
  {old now : GuideFields}

variable {aa bb first stop : SiteEnd S V G}
  {base : Sites tab aa bb} {piece : base.Local first stop}
  {len : ℕ} {patch : ArchivePatch piece site len}
  {K : Finset Shortcut} {oldTab : CandidateTable V}
  {prior : Opposite (K:=K) oldTab base.bands} {l r' : Point} {view : SpliceView}
local notation "fringe_" => FringeInput piece prior view l r' T

variable {aa' bb' : SiteEnd S T H} {result : Sites tab aa' bb'}
local notation "closed_" => Icc (Prod.fst (SiteEnd.point first)) (Prod.fst (SiteEnd.point stop))
local notation "front_" => SameMarks n n' (Expanded.front (ArchivePatch.old patch)) (Sites.Local.before (ArchivePatch.window patch))
local notation "back_" => SameMarks n n' (Expanded.back (ArchivePatch.old patch)) (Sites.Local.after (ArchivePatch.window patch))

theorem subchain_unique (part : site.Local p q) (nd : ((keys site).map n.id).Nodup) :
    ((keys part.live).map n.id).Nodup := by
  obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp (key_last part.before)
  rw [key_window part pre eq,List.map_append,List.map_append] at nd
  exact (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1

theorem GuideFields.renewed (old : GuideFields) (fr : fringe_) (br : patch.Brackets l r')
    (earlier : old.exits.Valid n base) (pinned : Pinned base n old.pins)
    (agree : ∀k,k∈keys patch.old.front ∨ k∈keys patch.old.back → n'.dataFor k=n.dataFor k)
    (line : StationLine book n'.atSite n'.port result) (nd : ((keys result).map n'.id).Nodup)
    (same : SameMarks n' n' site result)
    (change : Band ps first.point.1 stop.point.1 T H)
    (outside : ∀p : Point,p.1∉closed_ → p∈ClippedChain T H → p∈ClippedChain T G) :
    let call := old.write book (n.atSite patch.low) patch.window.live.scanRows ps
    call.ret.exits.Valid n' result ∧ Pinned result n' call.ret.pins ∧
      call.time≤50*patch.window.live.records.length+22*ps.length+45 := by
  obtain ⟨front,back⟩ := wings_same fr br agree
  have addr : n.atSite patch.low=n'.atSite patch.low := by
    have mem : ownerKey patch.old.low∈keys patch.old.front :=
      List.mem_map_of_mem patch.old.front.last_record
    rw [Names.atSite,Names.atSite,patch.lowOwner,front.addr _ mem]
  rw [same.same] at nd
  have active := ((same.line line).slice patch.window).2.1
  obtain ⟨run,cost⟩ := old.written active (subchain_unique patch.window nd) change.order
    (fun z m => (band_extent patch _ ((change.mem _).mp m).2).1)
  rw [addr]
  exact ⟨run.exit_join front back earlier same line,run.pin_join fr br pinned front back change outside same,cost⟩

end Stations

end DCH.Merger.Physical.PaperReplace

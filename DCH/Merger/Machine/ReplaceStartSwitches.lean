module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartLine

/-! Supply station ports by a second pass over the original guard
and crossing streams. This charges the key reads even when creation
does not retain the command buffer from the directory pass. -/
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

local notation "sites_" => Seeding.Prepared.front (Archive.view (Stage.arc w))
local notation "ks_" => Catalog.input (sites_)
local notation "len_" => List.length (Sites.records (sites_))
local notation "fs_" => Catalog.Tables.fixed (Stage.tabs w)
local notation "rs_" => Stage.records w

def names (w : Stage I d) := Stations.directory d w.selected w.pairs w.faces
def switches (w : Stage I d) := Catalog.ports d w.tabs.fixed w.records (Catalog.input w.arc.view.front)

theorem switch_args (ok : w.Valid) : (switches w).ret=(ks_).map (names w).dataFor := by
  have r := ok.table
  have c := ok.covers
  have walk := Catalog.resolve r.active.data d (fs_) (Catalog.increasing (sites_))
    (r.choice.increasing w.legal) (List.Subset.refl (rs_))
    (fun _ m => r.choice.present (c.registered_keys m)) c.sequence
  refine walk.trans ?_
  apply List.map_congr_left
  rintro (q|q) _
  · rfl
  · rfl

variable (w) in
theorem choices : SelectedAt S (ks_) := by
  intro q h
  obtain ⟨v,_,eq⟩ := List.mem_map.mp h
  cases v with
  | selected c =>
    change Sum.inl c.origin=Sum.inl q at eq
    rw [←Sum.inl.inj eq]
    exact c.rays.vertex
  | equality e => cases eq

theorem linked_stations (ok : w.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    let call := link (seeds w).ret d (switches w).ret (rs_)
    StationLine call.ret (names w).atSite (names w).port (sites_) ∧
      call.time=46*(ks_).length+6 := by
  have al : (rs_).map Catalog.Record.point=(ks_).filterMap crossingOf := ok.covers.sequence
  have across : Accompanies (w.layout.source (!d)) S d (rs_) :=
    fun r m => ok.table.active.data.across r m (!d)
  have pts := (path ok (!d)).2.1.trans (w.legal.side_canonical (!d))
  have guard : ∀q,(names w).owner (.inl q)=w.selected q := fun _ => rfl
  obtain ⟨line,work⟩ := linked pts (seeded ok).1 guard (choices w) al across (names_unique ok.housed gp ex)
  rw [switch_args ok]
  exact ⟨(station_iff _).mpr line,work⟩

end Install

end Startup

end DCH.Merger.Physical.PaperReplace

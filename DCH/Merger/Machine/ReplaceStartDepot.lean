module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartGuide

/-! Construct the initial operational state. No condition on the
station line, exit fingers or reclaim table is passed to its constructor. -/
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

variable {v : Lanes I d}

def cabinet (w : Stage I d) (v : Lanes I d) : Cabinet I d S :=
  ⟨w.image,Overlay.storedRows _ (w.legal.side_canonical (!d)),Overlay.storedRows _ (w.legal.side_canonical d),
    w.arc.plan.right.out.cuts.toFinset,v.indexed w,v.back.store,w.first,w.selected,
    v.main.labels,v.back.labels,v.back.ports,v.main.ports,v.back.tape,(seeds w).ret,
    (stationBook w).ret,(guides w).ret⟩

def result (w : Stage I d) (v : Lanes I d) : Reclaim.Depot I d S :=
  ⟨cabinet w v,w.fieldsAt⟩

set_option maxHeartbeats 600000 in
theorem cabinet_valid (ok : w.Valid) (valid : v.Valid w)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    (cabinet w v).Valid := by
  have ready := valid.ported ok
  have idx := (seeded ok).1
  have line := (linked_stations ok gp ex).1
  obtain ⟨ends,links,_⟩ := guide ok gp ex
  exact
    ⟨⟨⟨ready,idx,line⟩,valid.main.index⟩,ends,links⟩

theorem checked (ok : w.Valid) (valid : v.Valid w)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    (result w v).Valid ∧ Reclaim.reversible (cabinet w v) := by
  have complete := cabinet_valid ok valid gp ex
  exact ⟨⟨complete,ok.space,ok.reclaim⟩,w.arc.view.initial.boundaries⟩

def stationCost (w : Stage I d) :=
  (seeds w).time+11*(w.arc.view.front.records.length+1)+1+(switches w).time+
    (stationBook w).time+(guides w).time+18

theorem station_bound (run : w.Runs) (ok : w.Valid)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    stationCost w≤2000*(1+I.left.length+I.right.length) := by
  have count : (ks_).length=len_+1 := by rw [input,List.length_map,List.length_cons]
  have width : (fs_).length=(I.side (!d)).length := by
    rw [←List.length_map (f:=Prod.fst),ok.table.choice.points]
  have sum : (I.side d).length+(I.side (!d)).length=N := by
    cases d
    · rfl
    · exact Nat.add_comm _ _
  have cut : (clipped w.arc.plan.left).length≤(I.side d).length :=
    clip_size run.geometric.first (w.legal.side_canonical d)
  have cost := (seeded ok).2
  have call := Catalog.ports_time d (fs_) (rs_) (ks_)
  have ins := (linked_stations ok gp ex).2
  have finish := (guide ok gp ex).2.2
  have space := ok.initial.space
  unfold ArchiveSpace.volume at space
  unfold switches at ins
  unfold stationCost stationBook switches
  omega

end Install

end Startup

end DCH.Merger.Physical.PaperReplace

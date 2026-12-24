module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartBindings

/-! Charge the physical site installation against the static input.
The bound includes all crossing owners, selected guards, the reclamation
table, the header and site allocations, and the equality sweep. -/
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

open Source Matching
namespace Archive
variable {legal : I.Legal} {u : Layout} {res : Source.Result} {v : Archive I d legal}

variable {addr : Tagged→ℕ} {ans : Catalog.Result} {startAt : ℕ} {tail : List SiteRow}
  {atlas : Atlas I u.source}

local notation "tabs_" => tables v u res
local notation "pool_" => Catalog.Tables.heap (tables v u res)
local notation "fs_" => Catalog.Tables.fixed (tables v u res)
local notation "rs_" => Catalog.Tables.crossings (tables v u res)
local notation "field_" => Catalog.Tables.fields (tables v u res)
local notation "s_" => Prepared.front (Archive.view v)
local notation "r_" => Prepared.back (Archive.view v)
local notation "n_" => List.length (Sites.records (Prepared.front (Archive.view v)))

def duration (v : Archive I d legal) (u : Layout) (res : Source.Result) :=
  let x := v.tables u res
  v.elapsed u res+(v.reserveRows u res).time+
    Catalog.finishTime d x.heap x.fixed x.crossings v.view.front

def housingRate (csp : ℕ) := initialRate csp+1000+Catalog.directoryRate*12

theorem Built.duration (z : v.Built u res addr) (ok : v.Valid)
    (gp : GeneralPosition I.points) (ex : exclusive I) (csp : ℕ) :
    Archive.duration v u res+phi (I:=I) (d:=d) (s_) (r_) csp≤
      housingRate csp*(1+I.left.length+I.right.length) := by
  obtain ⟨alloc,paid⟩ := z.allocate gp ex
  have one := account ok z csp
  have fixed := source_count I d
  have width := alloc.width
  have count := alloc.count
  have tags : (finiteTags I).card≤I.eventSet.card := Finset.card_filter_le ..
  have all_ := event_count I
  have stamp := alloc.store.time (z.cover ok gp ex)
  have space := ok.space
  unfold ArchiveSpace.volume at space
  have dirs := Nat.mul_le_mul_left Catalog.directoryRate
    (show n_+1≤12*(1+I.left.length+I.right.length) by omega)
  rw [←Nat.mul_assoc] at dirs
  simp only [Archive.duration,Catalog.finishTime,housingRate,Nat.add_mul]
  omega

theorem Built.capacity (z : v.Built u res addr)
    (gp : GeneralPosition I.points) (ex : exclusive I)
    (ret : Catalog.Returned (I:=I) (d:=d) (s_) u (startDir res) addr pool_ rs_ fs_ ans startAt tail atlas) :
    ans.result.heap.keys.card≤Reclaim.capacity I d tail.length := by
  have a := (z.allocate gp ex).1
  change ans.result.size≤_
  rw [ret.footprint,ret.directory,a.space,a.width.1,a.count,ret.cardinal,Reclaim.capacity]
  have small := z.space
  omega

end Archive

end Startup

end DCH.Merger.Physical.PaperReplace

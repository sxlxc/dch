module

public import DCH.Merger.Machine.ReplaceTurnClipped

/-! Install the seed links and the station list from the two synchronized output streams of the directory builder. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean ClipAccess
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Switch
variable {h : Storage} {root : ℕ} {xs : List Cell} {u w : Cell}

open Startup Startup.Source
open Reclaim (Keeps)
variable {u : Layout} {q : Point} {c : Cell} {i j : ℕ}
local notation "N" => I.left.length+I.right.length

open Reclaim
variable {X : Finset Point} {old : Depot I d X}
  {w₀ : Depot I d (I.side (!d)).toFinset}
  {a : Panel I d}

open Startup.Matching
namespace Panel
variable {ids : List ℕ} {n : ℕ} {addr : Tagged → ℕ}

open Stations Catalog Install
namespace Directory
variable {v : Directory a}

local notation "sites_" => Panel.main a
local notation "ks_" => Catalog.input (sites_)
local notation "len_" => List.length (Sites.records (sites_))
local notation "fs_" => Catalog.Tables.fixed (Directory.data v)
local notation "rs_" => Catalog.Tables.crossings (Directory.data v)

def seeds (v : Directory a) : TimeM ℕ Seeds := do
  TimeM.tick (5*v.data.fixed.length+1)
  buildSeeds 0 (a.base.source (!d)) (v.data.fixed.map Prod.snd)

theorem Valid.seeded (ok : v.Valid) :
    v.seeds.ret.Valid (a.base.source (!d)) S v.selected ∧
      v.seeds.time=25*(I.side (!d)).length+2 := by
  obtain ⟨_,nd⟩ := source_thread ok.base.paths.primary (!d)
  have pts := ok.base.paths.primary.points (!d)
  have choice := ok.table.choice
  have ids : (UpperChain S).map v.selected=v.data.fixed.map Prod.snd := by
    rw [←ok.base.legal.side_canonical (!d),←choice.points,List.map_map]
    apply List.map_congr_left
    rintro ⟨q,j⟩ h
    exact choice.known h
  have guards := choice.last
  rw [←ids] at guards
  obtain ⟨result,bill⟩ := Stations.build_correct (pts.trans (ok.base.legal.side_canonical (!d))) nd guards
  rw [ids] at result bill
  have count : (a.base.source (!d)).length=(I.side (!d)).length := by
    rw [←List.length_map (f:=Physical.Cell.point),pts]
  have width : v.data.fixed.length=(I.side (!d)).length := by
    rw [←List.length_map (f:=Prod.fst),choice.points]
  refine ⟨result,?_⟩
  simp only [Directory.seeds,TimeM.time_bind,TimeM.time_tick,bill]
  omega

def names (v : Directory a) := Stations.directory d v.selected v.owners v.faces
def switches (v : Directory a) := Catalog.ports d v.data.fixed v.data.crossings (Catalog.input a.main)
def book (v : Directory a) := Install.link v.seeds.ret d v.switches.ret v.data.crossings

theorem Valid.switch_args (ok : v.Valid) : v.switches.ret=(ks_).map v.names.dataFor := by
  have r := ok.table
  have c := ok.covers
  have walk := Catalog.resolve r.active.data d (fs_) (Catalog.increasing (sites_))
    (r.choice.increasing ok.base.legal) (List.Subset.refl (rs_))
    (fun _ m => r.choice.present (c.registered_keys m)) c.sequence
  refine walk.trans ?_
  apply List.map_congr_left
  rintro (q|q) _ <;> rfl

theorem Valid.linked (ok : v.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    StationLine v.book.ret v.names.atSite v.names.port a.main ∧ v.book.time=46*(ks_).length+6 := by
  have al : (rs_).map Catalog.Record.point=(ks_).filterMap crossingOf := ok.covers.sequence
  have across : Accompanies (a.base.source (!d)) S d (rs_) :=
    fun r m => ok.table.active.data.across r m (!d)
  have pts := (ok.base.paths.primary.points (!d)).trans (ok.base.legal.side_canonical (!d))
  have guard : ∀q,v.names.owner (.inl q)=v.selected q := fun _ => rfl
  have choose : SelectedAt S (ks_) := by
    intro q hit
    obtain ⟨z,_,eq⟩ := List.mem_map.mp hit
    cases z with
    | selected c =>
      change Sum.inl c.origin=Sum.inl q at eq
      rw [←Sum.inl.inj eq]
      exact c.rays.vertex
    | equality => cases eq
  obtain ⟨line,work⟩ := Install.linked pts ok.seeded.1 guard choose al across (names_unique ok.housed gp ex)
  rw [Directory.book,ok.switch_args]
  exact ⟨(station_iff _).mpr line,work⟩

end Directory

end Panel

end Switch

end DCH.Merger.Physical.PaperReplace

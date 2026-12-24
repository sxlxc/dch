module

public import DCH.Merger.Machine.ReplaceTurnGuide

/-! Remount the same cut and contact indexes using the new private directory. The public source rows are shared and the stationary tape is read from the final heap. -/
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

variable {t : EdgeTape (UpperChain (I.side (!d)).toFinset) EdgeLabels}

def arc (v : Directory a) : IndexedArchive a.table a.other a.K :=
  ⟨a.G,a.low,a.high,a.main,a.back,a.moving.store.ranges,a.moving.store.edge,v.rows,v.owners,v.faces⟩

def mount (v : Directory a) (t : EdgeTape (UpperChain S) EdgeLabels) : Cabinet I d S :=
  ⟨v.image,a.table,a.other,a.K,v.arc,a.fixed.store,v.start,v.selected,
    a.moving.tags,a.fixed.tags,a.fixed.ports,a.moving.ports,t,v.seeds.ret,v.book.ret,v.guides.ret⟩

def state (v : Directory a) (t : EdgeTape (UpperChain S) EdgeLabels) : Depot I d S :=
  ⟨v.mount t,v.fieldsAt⟩

theorem Valid.paired (ok : v.Valid) :
    v.arc.PairedRep (d:=d) a.fixed.store v.image v.start v.selected := by
  have rep := (Startup.index (I:=I) (d:=d) ok.base.ready).1
  obtain ⟨live,index,edges⟩ := ok.base.moving.guard
  exact ⟨⟨ok.housed,live,index.separate,index,edges,rep.forward⟩,
    ok.base.fixed.guard,rep.reverseCuts,rep.reverse,rep.crossings,rep.accounted⟩

theorem Valid.cabinet (ok : v.Valid) (gp : GeneralPosition I.points) (ex : exclusive I)
    (view_ : OriginTape (a.base.source (!d)) t) : (v.mount t).Valid := by
  have line := (ok.linked gp ex).1
  obtain ⟨exit,pin,_⟩ := ok.guide gp ex
  exact ⟨⟨⟨⟨⟨ok.paired,ok.base.moving.tags,ok.base.fixed.tags⟩,view_,ok.base.fixed.contacts⟩,
    ok.seeded.1,line⟩,ok.base.moving.contacts⟩,exit,pin⟩

theorem Valid.installed (ok : v.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    ∃t : EdgeTape (UpperChain S) EdgeLabels,AtSource v.heap (a.base.source (!d)) t ∧
      (v.state t).Valid ∧ reversible (v.state t).cabinet := by
  have path : a.base.Primary I v.heap := (sources ok.housed.links).primary
  obtain ⟨t,at_,tape⟩ := from_source (source_thread path (!d)).1
    ((path.points _).trans (ok.base.legal.side_canonical _))
  exact ⟨t,at_,⟨ok.cabinet gp ex tape,ok.space,ok.tracked⟩,ok.base.ready.boundaries⟩

theorem same (v : Directory a) (t : EdgeTape (UpperChain S) EdgeLabels) :
    (v.state t).loc.locate=a.loc ∧ ∀csp,(v.state t).phi csp=a.phi csp :=
  ⟨rfl,fun _ => rfl⟩

end Directory

end Panel

end Switch

end DCH.Merger.Physical.PaperReplace

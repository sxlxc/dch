module

public import DCH.Merger.Machine.ReplaceDirectCreateCache
public import DCH.Merger.Machine.ReplaceStartLanes

import Mathlib.Tactic

/-! Create a single resident merger. A crossing pass installs the cache from the public rows. No private directory, station heap, owner heap or second archive is part of this build. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open Startup.Source Startup.Install
open Startup.Catalog
variable {legal : I.Legal} {lay : Layout} {res : Startup.Source.Result}
  {arc : Startup.Archive I d legal} {addr : Tagged → ℕ}
  {cs : List Layout.Crossing} {rs : List Startup.Catalog.Record}
  {g : ReversePatch.Links.Store} {book : Spine.PinTables} {ids : Spine.Markers} {cache : Spine.Cache}
  {ticks cost : ℕ}
local notation "publicHeap_" => Prod.fst (TimeM.ret (Startup.Archive.bridges arc lay res))
local notation "crossed_" => Prod.snd (TimeM.ret (Startup.Archive.bridges arc lay res))
local notation "forward_" => Seeding.Prepared.front (Startup.Archive.view arc)
local notation "back_" => Seeding.Prepared.back (Startup.Archive.view arc)
local notation "size_" => I.left.length+I.right.length

structure Builder (I : Inputs) (d : Bool) where
  legal : I.Legal
  arc : Startup.Archive I d legal
  lay : Layout
  res : Startup.Source.Result
  addr : Tagged → ℕ
  atlas : Atlas I lay.source
  lanes : Lanes I d
  links : ReversePatch.Links.Store
  pins : Spine.PinTables
  markers : Spine.Markers
  cache : Spine.Cache
  loadTime : ℕ
  indexTime : ℕ

namespace Builder
variable (b : Builder I d)

def heap := (b.arc.bridges b.lay b.res).ret.1
def labels := crossingRows (b.arc.bridges b.lay b.res).ret.2

def image : SourceImage I :=
  ⟨b.heap,b.lay.root,b.lay.l,b.lay.r,b.lay.A,b.lay.B,b.lay.es,b.lay.room,Startup.Archive.startDir b.res,
    b.addr,fun _ => none,b.atlas,fun _ _ _ => none⟩

def sourceRoot (g : Bool) := headers b.lay.l b.lay.r g

def laneTime :=
  Access.work b.arc.plan.left b.res.state.heap (b.sourceRoot d) (b.lay.source d)+
  Access.work b.arc.plan.right b.res.state.heap (b.sourceRoot (!d)) (b.lay.source (!d))

def model : Model I d S :=
  ⟨b.image,Overlay.storedRows _ (b.legal.side_canonical (!d)),Overlay.storedRows _ (b.legal.side_canonical d),
    b.arc.plan.left.out.cuts.toFinset,b.arc.plan.right.out.cuts.toFinset,
    ⟨.equality b.arc.low,.equality b.arc.high,b.arc.view.front,b.arc.view.back⟩,
    ⟨b.lanes.main.store,b.lanes.main.labels,b.lanes.main.ports⟩,
    ⟨b.lanes.back.store,b.lanes.back.labels,b.lanes.back.ports⟩,
    b.links,b.pins,b.markers,b.cache⟩

def time :=
  b.arc.elapsed b.lay b.res+b.laneTime+b.labels.time+b.loadTime+b.indexTime+16

def result : CallResult (Active I) :=
  ⟨⟨d,S,b.model⟩,b.res.output,b.time,b.res.peak+b.model.size+16*b.time⟩

structure Runs : Prop where
  geometric : b.arc.Runs
  splice : Startup.Source.Executes I b.res
  left : b.lanes.main.Runs b.arc.plan.left b.res.state.heap (b.sourceRoot d) (b.lay.source d)
  right : b.lanes.back.Runs b.arc.plan.right b.res.state.heap (b.sourceRoot (!d)) (b.lay.source (!d))
  loaded : Spine.LoadTables b.arc.view.front b.arc.view.back
    (clipped b.arc.plan.left) (clipped b.arc.plan.right) b.links b.pins b.loadTime
  filled : Startup.Catalog.Initialize d b.links b.heap b.labels.ret (Spine.rows b.arc.view.front).ret
    (ReversePatch.packet (Spine.hook b.arc.view.back.blocks).ret).ret b.markers b.cache b.indexTime

structure Checked : Prop where
  initial : b.arc.Valid
  source : b.arc.Built b.lay b.res b.addr
  linked : b.image.links
  one : b.lanes.main.Valid b.arc.plan.left (b.lay.source d)
  two : b.lanes.back.Valid b.arc.plan.right (b.lay.source (!d))
  lanes : b.laneTime≤187*(size_)+12
  live : Spine.Resident b.links b.arc.view.front b.arc.view.back
  anchored : Spine.Anchored b.arc.view.front b.arc.view.back b.pins
  marked : Spine.Labelled b.arc.view.front b.markers (publicAt b.addr)
  index : Spine.Cached d b.links b.cache b.arc.view.front b.arc.view.back
  mounted : ∃t,Spine.Mount b.arc.view.front b.arc.view.back b.links t ∧ b.loadTime≤t+600*(size_)+12
  indexed : b.indexTime≤2124*(size_)+120

end Builder

end Direct

end DCH.Merger.Physical.PaperReplace

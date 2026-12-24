module

public import DCH.Merger.Machine.ReplaceTurnTables

/-! Run the native site writer, marker publications and equality cache sweep. The resulting directory covers the existing opposite certificate, with unchanged public locators. -/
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

structure Directory (a : Panel I d) where
  ids : List ℕ
  n : ℕ
  addr : Tagged → ℕ
  result : Catalog.Result
  start : ℕ
  rows : List SiteRow
  atlas : Atlas I a.base.source

namespace Directory
variable (v : Directory a)

def data := a.tabs v.ids
def selected := Catalog.selected v.data.fixed
def owners := Catalog.ownerMap v.data.crossings
def faces := Catalog.faceMap v.data.crossings d
def fieldsAt := v.data.fields
def heap := v.result.result.heap
def image := Catalog.packImage (I:=I) (d:=d) a.main a.base v.heap a.dir v.addr v.data.crossings v.atlas
def args := Catalog.commands d v.data.fixed v.data.crossings a.main
def time := a.cost v.ids v.n

structure Runs : Prop where
  packet : Packet a.base a.core.ret v.ids v.n
  write : Catalog.Runs d v.data.heap v.args.ret a.main.records.length v.result

structure Valid : Prop where
  base : a.Valid
  built : a.Built v.ids v.n v.addr
  table : Catalog.Book a.base I d a.dir v.addr v.data.heap v.data.crossings v.data.fixed
  covers : Catalog.Covered I d v.data.crossings a.main
  housed : Housed v.image d a.main v.start v.rows v.selected v.owners v.faces
  tracked : Reclaim.Indexed I v.owners v.faces v.fieldsAt
  space : v.heap.keys.card≤Reclaim.capacity I d v.rows.length
  duration : v.time≤directoryRate*(1+I.left.length+I.right.length)

theorem write (ok : a.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    ∃v : Directory a,v.Runs ∧ v.Valid := by
  obtain ⟨ids,n,addr,z⟩ := ok.bridges gp ex
  have setup := (z.setup ok gp ex).1
  have covered := z.cover ok gp ex
  obtain ⟨ans,first,tail,atlas,run,ret⟩ := setup.store.finish covered
    (Startup.index (I:=I) (d:=d) ok.ready).2 ok.ready.geometry.front
  let v : Directory a := ⟨ids,n,addr,ans,first,tail,atlas⟩
  refine ⟨v,⟨z.packet,run⟩,
    ⟨ok,z,setup.store,covered,ret.ready,setup.indexed,?_,z.duration ok gp ex⟩⟩
  change ans.result.size≤Reclaim.capacity I d tail.length
  rw [ret.footprint,ret.directory,setup.space,setup.width.1,setup.count,ret.cardinal,Reclaim.capacity]
  have small := z.space
  omega

end Directory

end Panel

end Switch

end DCH.Merger.Physical.PaperReplace

module

public import DCH.Merger.Machine.ReplaceTurnBridges

/-! Allocate owner pairs, faces and guard addresses on the other side. The crossing stream consumed by the writer is exactly the one produced by the matched sweep. -/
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

def allocate (a : Panel I d) (ids : List ℕ) :=
  Catalog.setup a.base d (a.bridges ids).ret.1 (a.bridges ids).ret.2

def tabs (a : Panel I d) (ids : List ℕ) := (a.allocate ids).ret

theorem Built.setup (z : a.Built ids n addr) (ok : a.Valid)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    Catalog.SetUp a.base I d a.dir addr (a.bridges ids).ret.1 (a.bridges ids).ret.2
      (a.tabs ids) ∧
    (a.allocate ids).time=89*(a.bridges ids).ret.2.length+15*(a.base.source (!d)).length+12 :=
  Catalog.assemble ⟨z.installed.primary,z.installed.links,z.installed.endLink,ok.legal,gp,ex⟩
    z.installed.clear z.contacts d

theorem Valid.gate (ok : a.Valid) (gp : GeneralPosition I.points) (ex : exclusive I)
    (e : EdgeEquality S V a.G) : finiteTag e.point∈finiteTags I := by
  obtain ⟨one,two⟩ := ok.ready.domain _ (ok.ready.covers e)
  refine Finset.mem_filter.mpr ⟨(finite_member ok.legal gp ex d (z:=finiteTag e.point) rfl).mpr ?_,rfl⟩
  exact ⟨((upperHull_iff_graph_or_ray _).mp e.front).resolve_right (fun ray => ray.2.1 one),
    ((upperHull_iff_graph_or_ray _).mp ((front_unchanged ok.ready.geometry.front e.inner).mp e.facing)).resolve_right
      (fun ray => ray.2.1 two)⟩

theorem Built.cover (z : a.Built ids n addr) (ok : a.Valid)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    Catalog.Covered I d (a.tabs ids).crossings a.main := by
  refine ⟨rfl,?_,ok.gate gp ex⟩
  have order := (z.setup ok gp ex).1.order
  have query := congrArg (List.map Tagged.point) z.sequence
  rw [Catalog.requested_eq]
  rw [List.map_map,←order] at query
  simp only [queries,Panel.contacts,TimeM.ret_bind,TimeM.ret_pure,(projected _).1,List.map_map] at query
  exact query

def cost (a : Panel I d) (ids : List ℕ) (n : ℕ) :=
  let t := a.tabs ids
  a.core.time+n+(a.bridges ids).time+(a.allocate ids).time+
    Catalog.finishTime d t.heap t.fixed t.crossings a.main

def directoryRate := 2000+Catalog.directoryRate*12

theorem Built.duration (z : a.Built ids n addr) (ok : a.Valid)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    a.cost ids n≤directoryRate*(1+I.left.length+I.right.length) := by
  obtain ⟨alloc,paid⟩ := z.setup ok gp ex
  have one := z.time
  have fixed := source_count I d
  have width := alloc.width
  have count := alloc.count
  have sub : (finiteTags I).card≤I.eventSet.card := Finset.card_filter_le ..
  have all_ := event_count I
  have stamp := alloc.store.time (z.cover ok gp ex)
  have space := ok.volume
  unfold ArchiveSpace.volume at space
  have dirs := Nat.mul_le_mul_left Catalog.directoryRate
    (show a.main.records.length+1≤12*(1+I.left.length+I.right.length) by omega)
  rw [←Nat.mul_assoc] at dirs
  simp only [cost,Catalog.finishTime,directoryRate,Nat.add_mul]
  omega

end Panel

end Switch

end DCH.Merger.Physical.PaperReplace

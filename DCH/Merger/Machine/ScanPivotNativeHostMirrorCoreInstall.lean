module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBill
import Mathlib.Tactic

/-! The three heap passes run on the streams emitted by the selected side, with the total charge tied to this execution. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Creation
open BridgeCode PaperReplace PaperReplace.Direct ClippedLookup Overlay ApplyShortcuts SpliceView
open HeapFrame (Names)
open scoped Classical

variable {h k : Storage} {i : ℕ} {I : Inputs} {d : Bool} {φ : Names} {manager : Direct.Active I}
local notation "initial_" => List.toFinset (Inputs.side I d)
open BridgeCode.Capture SharedHandle.Alignment TwoSource

namespace Plan
variable {a₀ : Plan manager d} {v₁ : MarkedVertex} {g₁ : CutGuard} {k₁ : Shortcut}
local notation "cuts_" => (a₀.model.G)
local notation "board_" => (a₀.proof.slab)
local notation "path_" => (UpperChain (discretize initial_ cuts_))
local notation "side_" => (manager.source)
local notation "foot_" => (footprint (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
  (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)) (book φ side_))

variable {id : Map} {edges : Incidents} {atlas : Atlas I (relocated φ manager.source)}
local notation "pub_" => (locate (book φ side_))
local notation "atRoom_" => (fun p => roomsAt φ side_ p true)

variable {t n c₁ c₂ c₃ : ℕ} {j u : Storage}

def orders (a : Plan manager d) :=
  a.model.panel.clipped.ret.map Label.sample ++
    a.model.moving.store.ranges.map (Label.guard ∘ CutGuard.cut) ++
    (I.side d).map Label.record ++ (I.side d).map Label.binding

theorem orders_eq (a : Plan manager d) (ok : manager.Valid) : a.orders=a.labels := by
  unfold orders labels
  rw [(a.streams ok).2.1,←List.map_map (f:=MarkedVertex.p) (g:=Label.record),
    ←List.map_map (f:=MarkedVertex.p) (g:=Label.binding),a.points ok]
  rfl

/-- The input incident stream is aligned with the source. The public
constructor below starts with two empty incident fields at each mark. -/
structure Install (a : Plan manager d) (φ : Names) (id : Map) (edges : Incidents)
    (h u : Storage) (cost : ℕ) where
  reserved : Storage
  filled : Storage
  allocTime : ℕ
  fillTime : ℕ
  hookTime : ℕ
  allocate : Stock h id a.orders reserved allocTime
  fill : Fill reserved id ((a.feed id edges).emit d) filled fillTime
  hook : Hook filled id (locate (book φ manager.source)) (fun p => roomsAt φ manager.source p true)
    ((a.feed id edges).scan.1.map Prod.fst) u hookTime
  charge : cost=a.elapsed+a.model.panel.clipped.time+(a.feed id edges).bill+allocTime+fillTime+hookTime

theorem live_marks (a : Plan manager d) (id : Map) (edges : Incidents) (ok : manager.Valid) :
    (a.feed id edges).scan.1.map Prod.fst=a.proof.slab.marks := by
  rw [a.feed_scan id edges ok]
  simp only [tickets,List.map_map,Function.comp_def]
  exact List.map_id _

theorem Stock.ticks {xs} (s : Stock h id xs j c₁) :
    c₁=3*xs.length+1 := by
  induction s with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons];omega

theorem Fill.ticks {rs : Entries} (s : Fill h id rs j c₂) :
    c₂=11*rs.length+1 := by
  induction s with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons];omega

theorem Hook.ticks {root room ms} (s : Hook h id root room ms j c₃) :
    c₃=5*ms.length+1 := by
  induction s with
  | nil => rfl
  | cons _ _ _ ih => rw [List.length_cons];omega

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core

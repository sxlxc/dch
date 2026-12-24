module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreEmit
import Mathlib.Tactic

/-! Wire the three sample scans and the owner pass to a single row emission program. -/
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

abbrev Books := List (Point × ℕ × Word × Word)
def bindings (d : Bool) (bs : Books) : Entries := bs.map fun ⟨p,r,a,b⟩ =>
  (.binding p,fun f => if f=sourceField d then .ptr r else
    match f.val with
    | 4 => a
    | 5 => b
    | _ => .nil)

def toBooks (id : Map) (edges : Incidents) (ps : List Point) : Books :=
  ps.map fun p => (p,id (.record p),edges p false,edges p true)

theorem binding_spec (d : Bool) (id : Map) (edges : Incidents) (ms : List MarkedVertex) :
    bindings d (toBooks id edges (ms.map MarkedVertex.p))=
      ms.map (fun v => (Label.binding v.p,bookRow d id edges v.p)) := by
  simp only [bindings,toBooks,List.map_map]
  rfl

/-- Stream inputs to the clip layout pass. Samples, guards and records
carry their allocation pointers. Incident links arrive in source order. -/
structure Feed where
  samples : List (Point × ℕ)
  ranges : List (CutGuard × ℕ)
  source : List Point
  books : Books

def Feed.ends (f : Feed) (right : Bool) :=
  gather f.samples (f.ranges.map (fun g => facePoint g.1.cut (if right then g.1.hi else g.1.lo)))

def Feed.scan (f : Feed) := owners f.ranges f.source
def Feed.bare (f : Feed) :=
  gather f.samples ((f.scan.1.filter (fun v => v.2.isNone)).map (fun v => v.1.p))

def Feed.emit (f : Feed) (d : Bool) : Entries :=
  lace .nil f.samples ++ extents (f.ranges.map Prod.fst) (f.ends false).1 (f.ends true).1 ++
  records f.scan.1 f.bare.1 ++ bindings d f.books

def feed (a : Plan manager d) (id : Map) (edges : Incidents) : Feed where
  samples := sourced (id ∘ Label.sample) a.model.panel.clipped.ret
  ranges := taggedGuards id a.model.moving.store.ranges
  source := I.side d
  books := toBooks id edges (I.side d)

theorem feed_scan (a : Plan manager d) (id : Map) (edges : Incidents) (ok : manager.Valid) :
    (a.feed id edges).scan=(tickets id a.proof.slab.marks,a.scan.2) := by
  unfold Feed.scan feed
  dsimp only
  rw [owners_spec,←(a.streams ok).1]
  rfl

theorem feed_ends (a : Plan manager d) (id : Map) (edges : Incidents)
    (ok : manager.Valid) (right : Bool) :
    (a.feed id edges).ends right=a.seek id (a.requests right) := by
  simp only [Feed.ends,feed,taggedGuards,List.map_map,(a.streams ok).2.1]
  rfl

theorem feed_bare (a : Plan manager d) (id : Map) (edges : Incidents) (ok : manager.Valid) :
    (a.feed id edges).bare=a.seek id a.direct := by
  rw [Feed.bare,a.feed_scan id edges ok]
  simp only [feed,(a.streams ok).2.1,tickets,List.filter_map,List.map_map,
    Function.comp_def,Option.isNone_map]
  rfl

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core

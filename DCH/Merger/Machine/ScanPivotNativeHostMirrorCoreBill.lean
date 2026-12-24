module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreFeed
import Mathlib.Tactic

/-! Identify the emitted rows and charge the traversal and arithmetic costs of preparing them. -/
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

theorem points (a : Plan manager d) (ok : manager.Valid) :
    a.proof.slab.marks.map MarkedVertex.p=I.side d :=
  a.valid.rep.marks.geometry.points.trans (((a.chosen.correct ok).1.panel.legal.side_canonical d).symm)

theorem emitted (a : Plan manager d) (id : Map) (edges : Incidents) (ok : manager.Valid) :
    (a.feed id edges).emit d=a.layout id edges := by
  rw [Feed.emit,a.feed_bare id edges ok,a.feed_ends id edges ok,a.feed_ends id edges ok,
    a.feed_scan id edges ok,(a.seek_direct id).1,(a.seek_ends id false).1,(a.seek_ends id true).1]
  have bs := binding_spec d id edges a.proof.slab.marks
  rw [a.points ok] at bs
  have fst : (taggedGuards id a.model.moving.store.ranges).map Prod.fst=a.proof.slab.ranges := by
    simp only [taggedGuards,List.map_map,Function.comp_def]
    exact List.map_id _
  simp only [feed,(a.streams ok).2.1,lace_spec,bs,fst,requests,direct,List.map_map]
  exact congrArg₂ List.append
    (congrArg₂ List.append
      (congrArg₂ List.append rfl (extents_spec id a.proof.slab.ranges))
      (records_spec id a.proof.slab.marks)) rfl

/-- Work besides the creation of the clipped path and the actual
reservation, writes and hooks. The fee counts the three searches,
the addressed owner test, materializing the input and query streams,
emission, and concatenating the four output lists. -/
def Feed.bill (f : Feed) :=
  (f.ends false).2+(f.ends true).2+f.bare.2+20*f.scan.2+
  8*f.samples.length+24*f.ranges.length+10*f.source.length+
  9*f.samples.length+22*f.ranges.length+12*f.scan.1.length+8*f.books.length+
  3*(f.samples.length+f.ranges.length+f.scan.1.length)+20

theorem bill_bound (a : Plan manager d) (id : Map) (edges : Incidents) (ok : manager.Valid) :
    a.elapsed+a.model.panel.clipped.time+(a.feed id edges).bill ≤ 640*(I.side d).length+44 := by
  obtain ⟨_,clip,n,b,t⟩ := a.streams ok
  have m := (a.labels_bound ok).2
  have paid : a.scan.2≤3*(I.side d).length+2*a.model.moving.store.ranges.length :=
    cutOwners_cost ..
  have l := (a.seek_ends id false).2
  have r := (a.seek_ends id true).2
  have w := (a.seek_direct id).2
  rw [←clip] at l r w
  rw [Feed.bill,a.feed_bare id edges ok,a.feed_ends id edges ok,a.feed_ends id edges ok,
    a.feed_scan id edges ok]
  simp only [feed,sourced,taggedGuards,toBooks,tickets,List.length_map]
  omega

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core

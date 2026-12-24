module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreResident
import Mathlib.Tactic

/-! The allocation stream has no duplicate requests and contains at most nine requests per source point. -/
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

theorem labels_nodup (a : Plan manager d) : a.labels.Nodup := by
  have cuts := a.valid.rep.marks
  have uniq : (a.proof.slab.ranges.map CutGuard.cut).Nodup := by
    rw [List.nodup_map_iff_inj_on]
    · intro g m g' m' eq
      exact (cuts.handles _ m).symm.trans ((congrArg _ eq).trans (cuts.handles _ m'))
    apply cuts.extents.order.imp
    intro g u h eq
    subst u
    exact h.not_ge g.width
  have nodup (S : Finset Point) : (UpperChain S).Nodup :=
    (upperChain_increasing S).imp (fun h eq => h.ne (congrArg Prod.fst eq))
  have marks : (a.proof.slab.marks.map MarkedVertex.p).Nodup := by
    rw [cuts.geometry.points]
    exact nodup _
  unfold labels
  rw [←List.map_map,←List.map_map,←List.map_map]
  simp only [List.nodup_append]
  refine ⟨⟨⟨(nodup _).map (fun _ _ => Label.sample.inj),uniq.map (fun _ _ => Label.guard.inj),?_⟩,
    marks.map (fun _ _ => Label.record.inj),?_⟩,marks.map (fun _ _ => Label.binding.inj),?_⟩ <;>
    simp only [List.mem_append,List.mem_map] <;> grind

theorem labels_bound (a : Plan manager d) (ok : manager.Valid) :
    a.labels.length≤9*(I.side d).length ∧ a.proof.slab.marks.length=(I.side d).length := by
  obtain ⟨_,_,n,b,_⟩ := a.streams ok
  rw [(a.streams ok).2.1] at n
  have points := a.valid.rep.marks.geometry.points.trans
    (((a.chosen.correct ok).1.panel.legal.side_canonical d).symm)
  have eq := congrArg List.length points
  rw [List.length_map] at eq
  change a.proof.slab.ranges.length≤_ at b
  simp only [labels,List.length_append,List.length_map]
  exact ⟨by omega,eq⟩

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core

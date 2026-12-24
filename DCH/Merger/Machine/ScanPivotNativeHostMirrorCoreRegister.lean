module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreAttach
import Mathlib.Tactic

/-! The assembled and attached guard representation supplies the Side required by the replacement code. -/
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

namespace Guide
open Historical GuardIndex
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "Line" => GuardSeek.Row S V G
variable {a b : SiteEnd S V G} {ss : Sites table a b} {g : Bool}

variable {id : Plan.Map} {xs ys : List (Plan.Label × ℝ)} {u : Storage}
variable {ps : List Point} {j : Storage} {c₁ c₂ cost : ℕ}

open FingerTree.Code.Flow
local notation "queries_" => (refs id (queue g ps))
local notation "events_" => (refs id (targets g ss))
local notation "markers_" => (rows g ss (markerAt id))

variable {src : List Cell} {loc : SiteEnd S V G → ℕ}
  {as_ : List ℕ} {m : Memory} {v : Storage}


theorem thread_copy {ls : List (GuardSeek.Row S V G)}
    (keep : Shield h k as_) (old : GuardSeek.Thread h g loc ls) :
    GuardSeek.Thread k g loc ls := by
  induction ls with
  | nil => trivial
  | cons z zs ih =>
    exact ⟨keep.other _ _ (by cases g <;> decide) (by cases g <;> decide) _ old.1,
      keep.other _ _ (by cases g <;> decide) (by cases g <;> decide) _ old.2.1,ih old.2.2⟩

structure Installed (k : Storage) (id : Plan.Map) (g : Bool) (ss : Sites table a b)
    (ps : List Point) (loc : SiteEnd S V G → ℕ) (src : List Cell) : Prop where
  thread : GuardSeek.Thread k g loc (rows g ss (markerAt id))
  fingers : GuardSeek.Fingers k g (rows g ss (markerAt id)) (refs id (queue g ps))
  attached : GuardFingers.Attached k g (refs id (queue g ps)) src

def Installed.side (ready : Installed k id g ss ps loc src) :
    GuardFingers.Side k g ss.certs ss.equalities markers_ loc src :=
  ⟨archive _ _ _,ready.thread,queries_,ready.fingers,ready.attached⟩

theorem Linked.install (w : Linked h k id g ss ps loc) (run : Attach k g id src u cost)
    (nd : (src.map Cell.addr).Nodup) (pts : src.map Cell.point=ps) :
    Installed u id g ss ps loc src := by
  have sh := run.shield (List.Subset.refl _)
  exact ⟨thread_copy sh w.thread,fun z m => sh.other _ _ (by decide) (by decide) _
    (w.fingers z m),run.attached nd pts⟩

theorem Installed.transfer (old : Installed h id g ss ps loc src)
    (keep : Shield h k as_) (preserved : ∀x∈src,∀w,
      read h x.addr (GuardFingers.sourceField g)=some w → read k x.addr (GuardFingers.sourceField g)=some w) :
    Installed k id g ss ps loc src := by
  refine ⟨thread_copy keep old.thread,
    fun z m => keep.other _ _ (by decide) (by decide) _ (old.fingers z m),?_⟩
  intro x m
  obtain ⟨i,mi,rd⟩ := old.attached x m
  exact ⟨i,mi,preserved x m _ rd⟩

theorem Linked.extendsHeap (w : Linked h k id g ss ps loc) : Merger.Physical.Extends h k :=
  fun _ _ r => (w.old _ (Finmap.mem_of_lookup_eq_some r)).trans r

theorem Linked.shield (w : Linked h k id g ss ps loc) : Shield h k as_ :=
  ⟨fun _ m _ => w.old _ m,fun _ _ _ _ _ => SourceSplice.Extends.read w.extendsHeap⟩

theorem Linked.fresh (w : Linked h k id g ss ps loc) :
    (∀z∈markers_,z.addr∉h.keys) ∧ (∀z∈queries_,z.1∉h.keys) := by
  constructor
  · intro z m
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    exact w.away (.sample p.point) (List.mem_append_right _
      (List.mem_map.mpr ⟨(.sample p.point,faceKey g p),List.mem_map_of_mem (List.mem_reverse.mpr mp),rfl⟩))
  intro z m
  obtain ⟨x,mx,eq⟩ := query_key m
  rw [←eq]
  exact w.away _ (List.mem_append_left _ mx)

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core

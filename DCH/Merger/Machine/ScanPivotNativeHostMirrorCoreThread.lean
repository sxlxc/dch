module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSweep
import Mathlib.Tactic

/-! Recycle the target rows into the physical directional guard threads after the incidence program returns. -/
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

variable {loc : SiteEnd S V G → ℕ} {zs : List (SiteEnd S V G)}

/-- The guard stream is now traversed in outward order. Reuse each
temporary incidence cell as a link to its station and next guard. -/
def nodeRow (g : Bool) (dest : ℕ) (next : Word) : Plan.Row := fun f =>
  if f=GuardSeek.markField g then .ptr dest else
  if f=GuardSeek.threadField g then next else .nil

def nodes (g : Bool) (id : Plan.Map) (loc : SiteEnd S V G → ℕ) :
    List (SiteEnd S V G) → Plan.Entries
  | [] => []
  | p::zs =>
    let next := (zs.head?.map (fun z => Word.ptr (id (.sample z.point)))).getD .nil
    (.sample p.point,nodeRow g (loc p) next)::nodes g id loc zs

theorem nodes_labels (g : Bool) (id : Plan.Map) (loc : SiteEnd S V G → ℕ)
    (zs : List (SiteEnd S V G)) :
    (nodes g id loc zs).map Prod.fst=zs.map (Plan.Label.sample ∘ SiteEnd.point) := by
  induction zs with
  | nil => rfl
  | cons z zs ih => rw [nodes,List.map_cons,List.map_cons,ih];rfl

theorem nodes_stream (ready : Plan.Loaded h id (nodes g id loc zs)) :
    GuardSeek.Thread h g loc (zs.map (marker g (markerAt id))) := by
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    rw [nodes] at ready
    have head := ready _ List.mem_cons_self
    dsimp only at head
    refine ⟨?_,?_,ih (fun _ m => ready _ (.tail _ m))⟩
    · simp only [FingerTree.Code.read,marker,markerAt,head]
      cases g <;> rfl
    simp only [FingerTree.Code.read,marker,markerAt,head]
    cases g <;> cases zs <;> rfl

theorem nodes_jobs (g : Bool) (ss : Sites table a b) (id : Plan.Map) (loc : SiteEnd S V G → ℕ) :
    (nodes g id loc (sites g ss)).map Prod.fst=((targets g ss).map Prod.fst).reverse := by
  rw [nodes_labels,targets,List.map_map,List.map_reverse,List.reverse_reverse]
  rfl

theorem nodes_subset (loc : SiteEnd S V G → ℕ) :
    (nodes g id loc (sites g ss)).map Prod.fst⊆jobs g ss ps := by
  rw [nodes_jobs]
  exact fun _ m => List.mem_append_right _ (List.mem_reverse.mp m)

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core

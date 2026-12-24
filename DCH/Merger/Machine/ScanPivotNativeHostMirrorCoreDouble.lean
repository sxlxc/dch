module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreIssue
import Mathlib.Tactic

/-! Two installed guard streams for one source, with both tables retained on the common final heap. -/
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
  {as_ : List ℕ} {m : Memory}


structure Double (h u : Storage) (ss : Sites table a b) (ps : List Point)
    (loc : SiteEnd S V G → ℕ) (src : List Cell) (cost : ℕ) where
  mid : Storage
  red : Plan.Map
  blue : Plan.Map
  start : ℕ
  finish : ℕ
  left : Issued h mid red false ss ps loc src start
  right : Issued mid u blue true ss ps loc src finish
  charge : cost=start+finish

theorem double (ss : Sites table a b) (inc : Plan.Increasing ps) (loc : SiteEnd S V G → ℕ)
    (nd : (src.map Cell.addr).Nodup) (pts : src.map Cell.point=ps) (live : ∀x∈src,x.addr∈h.keys) :
    ∃u cost,Nonempty (Double h u ss ps loc src cost) := by
  obtain ⟨red,k,t,⟨left⟩⟩ := issue false ss inc loc nd pts live
  obtain ⟨blue,u,v,⟨right⟩⟩ := issue true ss inc loc nd pts (fun _ m => left.keep (live _ m))
  exact ⟨u,t+v,⟨⟨k,red,blue,t,v,left,right,rfl⟩⟩⟩

namespace Double
variable (v : Double h u ss ps loc src cost)
def names (g : Bool) := if g then v.blue else v.red

theorem complete (g : Bool) : Installed u (v.names g) g ss ps loc src := by
  cases g
  · exact v.right.preserve v.left.result (.inl (by decide))
  exact v.right.result

theorem fresh (g : Bool) :
    (∀z∈rows g ss (markerAt (v.names g)),z.addr∉h.keys) ∧
    (∀z∈refs (v.names g) (queue g ps),z.1∉h.keys) := by
  cases g
  · exact v.left.data.fresh
  exact ⟨fun _ m hit => v.right.data.fresh.1 _ m (v.left.keep hit),
    fun _ m hit => v.right.data.fresh.2 _ m (v.left.keep hit)⟩

include v
theorem keep : h.keys⊆u.keys := v.left.keep.trans v.right.keep

theorem shield (sub : src.map Cell.addr⊆as_) : Shield h u as_ :=
  (v.left.shield sub).trans (v.right.shield sub)

theorem bound :
    cost≤116*(ps.length+ss.records.length+1)+34 ∧
    u.keys.card≤h.keys.card+2*(ps.length+ss.records.length+1) := by
  have a := v.left.time
  have b := v.right.time
  have c := v.left.space
  have d := v.right.space
  rw [v.charge]
  omega

end Double
end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core

module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRegister
import Mathlib.Tactic

/-! Build and attach one directional table, keeping installed tables at all other source fields. -/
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


structure Issued (h u : Storage) (id : Plan.Map) (g : Bool) (ss : Sites table a b)
    (ps : List Point) (loc : SiteEnd S V G → ℕ) (src : List Cell) (cost : ℕ) where
  k : Storage
  first : ℕ
  last : ℕ
  built : Assembly h k id g ss ps loc first
  data : Linked h k id g ss ps loc
  attached : Attach k g id src u last
  result : Installed u id g ss ps loc src
  charge : cost=first+last
  time : cost≤58*(ps.length+ss.records.length+1)+17
  space : u.keys.card≤h.keys.card+ps.length+ss.records.length+1
  peak : built.scan.space≤h.keys.card+ps.length+ss.records.length+1

theorem issue (g : Bool) (ss : Sites table a b) (inc : Plan.Increasing ps) (loc : SiteEnd S V G → ℕ)
    (nd : (src.map Cell.addr).Nodup) (pts : src.map Cell.point=ps) (live : ∀x∈src,x.addr∈h.keys) :
    ∃id u cost,Nonempty (Issued h u id g ss ps loc src cost) := by
  obtain ⟨id,k,t,run,w,time,peak,space⟩ := assemble h g ss inc loc
  obtain ⟨u,put⟩ := attach g id (fun x m => w.keep (live x m))
  have len := congrArg List.length pts
  rw [List.length_map] at len
  exact ⟨id,u,_,⟨⟨k,t,_,run,w,put,w.install put nd pts,rfl,by omega,by rw [put.keys];exact space,peak⟩⟩⟩

variable {id' : Plan.Map} {f : Bool} {ys' : List Cell} {zs : List Point}
  {S' V' : Finset Point} {G' : Finset Shortcut} {table' : CandidateTable S'}
  {a' b' : SiteEnd S' V' G'} {ss' : Sites table' a' b'} {loc' : SiteEnd S' V' G' → ℕ}

theorem Issued.shield (w : Issued h u id g ss ps loc src cost)
    (sub : src.map Cell.addr⊆as_) : Shield h u as_ :=
  w.data.shield.trans (w.attached.shield sub)

theorem Issued.keep (w : Issued h u id g ss ps loc src cost) : h.keys⊆u.keys :=
  w.attached.keys.symm ▸ w.data.keep

theorem Issued.preserve (w : Issued h u id g ss ps loc src cost)
    (old : Installed h id' f ss' zs loc' ys') (sep : f≠g ∨ (ys'.map Cell.addr).Disjoint (src.map Cell.addr)) :
    Installed u id' f ss' zs loc' ys' := by
  refine old.transfer (w.shield (List.Subset.refl _)) ?_
  intro x m word rd
  have held := SourceSplice.Extends.read w.data.extendsHeap rd
  rcases sep with ne|clear
  · exact (w.attached.other f ne _).trans held
  unfold FingerTree.Code.read
  rw [w.attached.outside (clear (List.mem_map_of_mem m))]
  exact held

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core

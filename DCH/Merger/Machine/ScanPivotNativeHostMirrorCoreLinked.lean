module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreThread
import Mathlib.Tactic

/-! Show that converting target records to guard links retains the incident pointers and all preexisting rows. -/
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

variable {loc : SiteEnd S V G → ℕ} {n : Memory} {c₃ : ℕ}
local notation "nodes_" => (nodes g id loc (sites g ss))

theorem query_key {z} (m : z∈queries_) :
    ∃x∈(queue g ps).map Prod.fst,id x=z.1 := by
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
  exact ⟨q.1,List.mem_map_of_mem mq,rfl⟩

theorem frame_row (frame : Incidence.Frame k n.heap queries_)
    (off : i∉(queries_).map Prod.fst) (live : i∈k.keys) : n.heap.lookup i=k.lookup i := by
  obtain ⟨r,old⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  have all (f : Fin 9) : read n.heap i f=some (r f) :=
    (frame i f (.inl off)).trans (by simp [FingerTree.Code.read,old])
  obtain ⟨z,nr,_⟩ := FingerTree.Code.fetch (all 0)
  have eq : z=r := by
    funext f
    simpa only [FingerTree.Code.read,nr,Option.map_some,Option.some.injEq] using all f
  rw [nr,old,eq]

structure Linked (h u : Storage) (id : Plan.Map) (g : Bool) (ss : Sites table a b)
    (ps : List Point) (loc : SiteEnd S V G → ℕ) : Prop extends Plan.Reserved h id (jobs g ss ps) u where
  thread : GuardSeek.Thread u g loc (rows g ss (markerAt id))
  fingers : GuardSeek.Fingers u g (rows g ss (markerAt id)) (refs id (queue g ps))

theorem linked (w : Streams h k id g ss ps) (inc : Plan.Increasing ps) (keys : n.heap.keys=k.keys)
    (frame : Incidence.Frame k n.heap queries_) (out : GuardSeek.Fingers n.heap g markers_ queries_)
    (last : Plan.Fill n.heap id nodes_ u c₃) : Linked h u id g ss ps loc := by
  have nd := List.nodup_append.mp (jobs_nodup g ss inc)
  have sub : (nodes_).map Prod.fst⊆jobs g ss ps := nodes_subset _
  have unique : ((nodes_).map Prod.fst).Nodup := by
    rw [nodes_jobs];exact List.nodup_reverse.mpr nd.2.1
  have ready := last.loaded unique (fun _ m _ r => w.inj _ (sub m) _ (sub r))
  have uk := last.keys.trans keys
  refine ⟨⟨?_,uk.symm ▸ w.keep,?_,w.away,w.inj,?_⟩,nodes_stream ready,?_⟩
  · intro i m
    refine (last.unchanged (fun _ mem eq => w.away _ (sub mem) (eq ▸ m))).trans
      ((frame_row frame ?_ (w.keep m)).trans (w.old _ m))
    intro bad
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp bad
    obtain ⟨x,mx,eq⟩ := query_key mz
    exact w.away _ (List.mem_append_left _ mx) (eq.symm ▸ m)
  · rw [uk];exact w.live
  · rw [uk];exact w.size
  intro z mz
  obtain ⟨x,mx,eq⟩ := query_key mz
  unfold FingerTree.Code.read
  rw [last.unchanged]
  · exact out z mz
  intro y my ne
  have same := w.inj x (List.mem_append_left _ mx) y (sub my) (eq.trans ne)
  rw [nodes_jobs] at my
  exact nd.2.2 _ mx _ (List.mem_reverse.mp my) same

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core

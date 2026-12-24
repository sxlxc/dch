module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreFlow
import Mathlib.Tactic

/-! Distinct requests for every guard and source incidence with an explicit size bound. -/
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

variable {ps : List Point}

def jobs (g : Bool) (ss : Sites table a b) (ps : List Point) :=
  (queue g ps).map Prod.fst ++ (targets g ss).map Prod.fst

theorem site_points (g : Bool) (ss : Sites table a b) :
    ((sites g ss).map SiteEnd.point).Nodup := by
  have all : ((a::ss.records).map SiteEnd.point).Nodup := by
    apply List.pairwise_map.mpr
    exact ss.sorted_entries.imp fun lt eq => lt.1.ne (congrArg Prod.fst eq)
  have sub := (compact_spec _ _ (sorted g ss)).1
  apply (sub.map SiteEnd.point).nodup
  cases g
  · rw [orderedSites,ite_eq_right (by decide),List.map_reverse]
    exact List.nodup_reverse.mpr all
  exact all

theorem jobs_nodup (g : Bool) (ss : Sites table a b) (inc : Plan.Increasing ps) :
    (jobs g ss ps).Nodup := by
  have nd : ps.Nodup := inc.imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  unfold jobs
  rw [List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · have rev : (if g then ps.reverse else ps).Nodup := by split <;> first | exact List.nodup_reverse.mpr nd | exact nd
    rw [queue,List.map_map]
    exact rev.map (fun _ _ => Plan.Label.record.inj)
  · have rev := List.nodup_reverse.mpr (site_points g ss)
    rw [←List.map_reverse] at rev
    rw [targets,List.map_map]
    have un := rev.map (f:=Plan.Label.sample) (fun _ _ => Plan.Label.sample.inj)
    rw [List.map_map] at un
    exact un
  intro x mx y my eq
  simp only [queue,targets,List.mem_map] at mx my
  grind

theorem counts (g : Bool) (ss : Sites table a b) (ps : List Point) :
    (queue g ps).length=ps.length ∧ (targets g ss).length≤ss.records.length+1 ∧
    (jobs g ss ps).length≤ps.length+ss.records.length+1 := by
  have n : (queue g ps).length=ps.length := by cases g <;> simp [queue]
  have r : (targets g ss).length≤ss.records.length+1 := by
    rw [targets,List.length_map,List.length_reverse]
    simpa only [rows,List.length_map] using length g ss (fun _ => 0)
  refine ⟨n,r,?_⟩
  rw [jobs,List.length_append,List.length_map,List.length_map,n]
  omega

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core

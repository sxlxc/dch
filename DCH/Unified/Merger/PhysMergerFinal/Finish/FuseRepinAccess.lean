module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRepinRows
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseLabels
import Mathlib.Tactic

/-! Rebinding shortcuts leaves every input to the post-pass physically accessible. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open AdjacentRun Seek
variable {job : Job} {dst : Data}

def HasOrigin (x : Data) (job : Job) :=
  ∃ u ∈ x.all, u.cache = job.west.vertex.cache ∧ u.point = job.west.vertex.point

theorem AdjacentRun.Processed.anchored (out : Processed x h root d vs dst g t gone)
    (lane : x.lane d = pre ++ vs ++ tail) (org : HasOrigin x job) : Anchored t.heap job vs := by
  obtain ⟨rel⟩ := out.relabeled
  let f := Relabel.loc rel.tags
  have seq : dst.lane d = pre.map f ++ vs.map f ++ tail.map f := by
    rw [rel.lane,lane,List.map_append,List.map_append]
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨u,mu,ca,pt⟩ := org
    have mm : f u ∈ dst.all := by rw [rel.all]; exact List.mem_map_of_mem mu
    rw [←ca,←pt]
    rcases List.mem_append.mp mm with m|m <;> exact (cached out.state out.compressed m).tag
  · intro v mv
    have mm : f v ∈ dst.lane d := by rw [seq];exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mv))
    exact ⟨(cached out.state out.compressed mm).row,(cached out.state out.compressed mm).tag⟩
  · intro l r xs eq
    have pos : dst.lane d = pre.map f ++ f l::f r::(xs.map f ++ tail.map f) := by
      simp [seq,eq]
    exact (Frame.init out.state (out.links d) out.compressed).next (v:=f l) (a:=f r) pos
  have nd := (out.state.lanes d).unique
  rw [seq,List.map_append,List.map_append] at nd
  have here := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
  rw [List.map_map] at here
  exact here

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse

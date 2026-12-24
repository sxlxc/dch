module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RestoredRows
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneSewn
import Mathlib.Tactic

/-! The stripped publication contains the exact locator and cache cells on both lanes. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)



open GraphRows (Raw)
variable {v : Loc} {word : Word} {g : Heap} {d : Bool} {w : SpineBack.Window}
  {name : Name} {row : TieBookWrapper.Row} {a'}

open PinCourse (Interval)
open Overlay Historical Set SpineCore.Init


open GraphRows
open DisjointCoreCreate.Relabel (loc)
variable {i : ℕ}


theorem Replayed.lane_cells
    (replay : a'.Replayed x (Excursion.tags q.selected.ls q.selected.rs))
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab (a'.sewn D name))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (nd : (x.hull.map Loc.addr).Nodup) (free : x.Unanchored) (d : Bool) :
    let heap := GraphRows.body x (a'.restored x D name)
    ∀ i (hi : i < (x.lane d).length),
      let v := (x.lane d)[i]
      let ids := (x.lane d).map Loc.addr
      v.side = d ∧ (v.base = none ↔ v.virtual = true) ∧
        heap.lookup v.cache = some (cacheRow v) ∧
        ∃ p q, x.hullLinks v p q ∧
          heap.lookup v.addr = some (locRow v (prev ids i) (DisjointCore.next ids i) p q) := by
  intro heap i hi
  have current := (List.getElem_mem hi : (x.lane d)[i] ∈ x.lane d)
  have mv := inAll current
  have r₀ := read_cache raw.canonical free mv
  have off := address_off raw.unique_body mv
  have addr : (x.lane d)[i].addr ∈ x.all.map Loc.addr := List.mem_map_of_mem mv
  have key : (x.lane d)[i].addr ∈ x.bodyIds := by simp [Data.bodyIds,Data.ids,addr]
  have past : i < (job.data.lane d).length := by simpa [replay.data.projection.lane] using hi
  let v := (job.data.lane d)[i]
  obtain ⟨side,virt,⟨row,rd,j₀,j₁,j₂,j₃,j₄,j₅,j₇⟩,_⟩ := (job.post.lanes d).cells i past
  have m : v ∈ job.data.lane d := List.getElem_mem past
  obtain ⟨s,lk,same,mark,links⟩ := replay.sewn_locator actual edit old raw rim nd m rd (j₇.imp_right And.left)
  have eq : (x.lane d)[i] = DisjointCoreCreate.Relabel.loc (Excursion.tags q.selected.ls q.selected.rs) v := by
    simp [v,replay.data.projection.lane]
  have eq₀ : (x.lane d)[i].addr = v.addr := by rw [eq];rfl
  have ids : (x.lane d).map Loc.addr = (job.data.lane d).map Loc.addr := by
    rw [replay.data.projection.lane,List.map_map];rfl
  refine ⟨by rw [eq];exact side,by rw [eq];exact virt,r₀,s 8,s 9,by rw [eq];exact links,?_⟩
  have read : (a'.sewn D name).lookup (x.lane d)[i].addr = some s := eq₀.symm ▸ lk
  have nd0 := raw.unique_body
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd0
  have word := restoreTag.loc nd0.1.1.1.1 mv read
    (by rw [eq];exact mark)
  rw [show heap = GraphRows.body x (a'.restored x D name) from rfl,GraphRows.body,mapped_read _ key (canonical_read x read),
    GraphRows.stripped,ite_eq_left addr,rewind_off off,eq,ids]
  rw [eq] at word
  apply congrArg some
  have sd : v.side = d := side
  funext j
  fin_cases j
  · exact (restoreTag.low _ _ _ _ _ (by decide)).trans <| (same 0 (by decide)).trans j₀
  · exact (restoreTag.low _ _ _ _ _ (by decide)).trans <| (same 1 (by decide)).trans j₁
  · exact (restoreTag.low _ _ _ _ _ (by decide)).trans <| (same 2 (by decide)).trans j₂
  · exact (restoreTag.low _ _ _ _ _ (by decide)).trans <| (same 3 (by decide)).trans j₃
  · exact (restoreTag.low _ _ _ _ _ (by decide)).trans <| (same 4 (by decide)).trans (j₄.trans (congrArg TieBookWrapper.bit sd.symm))
  · exact (restoreTag.low _ _ _ _ _ (by decide)).trans <| (same 5 (by decide)).trans j₅
  · rfl
  · exact word
  · exact restoreTag.low _ _ _ _ _ (by decide)
  · exact restoreTag.low _ _ _ _ _ (by decide)

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinReverseCover
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinSpan
import Mathlib.Tactic

/-! Old spacing and the wing estimates cover every stale cache. The erasure runs for a fixed cost. -/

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

open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

open TieBookWrapper (Row)
variable {m : Reader} {vs' : View} {v : Loc} {g before : Heap}
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open PinCourse Set SpineCore.Init
variable {x : Data} {w : Loc} {t : Params} {A : Inputs} {c : Columns}

theorem Saved.edited (a : Saved job vs') (model : Cross.Model t A I job.x c)
    (mem : v ∈ job.x.lane b) (ne : v ≠ job.a.pivot) (yes : Enabled job.x v)
    (size : intervalSize job.x t b v job.a.pivot ≤ wingWidth) :
    savedAt vs' bothSamples (.ptr v.cache) := by
  obtain ⟨l,r,eq,west_,east_⟩ := a.first.2
  rw [eq] at mem
  have ord := Selective.increasing model b
  rcases List.mem_append.mp mem with hv|hv
  · obtain ⟨i,mi,hit⟩ := west_.2 _ (by rw [wing_len];exact backward_mem eq ord hv yes size)
    exact ⟨_,List.mem_append_left _ (List.mem_map.mpr
      ⟨_,List.mem_append_left _ mi,rfl⟩),hit.symm⟩
  have m := (List.mem_cons.mp hv).resolve_left ne
  obtain ⟨i,mi,hit⟩ := east_.2 _ (by rw [wing_len];exact forward_mem eq ord m yes size)
  exact ⟨_,List.mem_append_left _ (List.mem_map.mpr
    ⟨_,List.mem_append_right _ mi,rfl⟩),hit.symm⟩

theorem Saved.complete (a : Saved job vs') (edit : PerturbedEdit I K b p xs J G flip) :
    Complete job vs' := by
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨_,_,_,live,ov⟩ := post.input
  obtain ⟨t,⟨_,cert,_⟩,⟨m,pair⟩,link,span⟩ :=
    (post.logical.geometry.and (((models post.logical).and (History.from_logical post.logical (!b))).and
      (job.post.links.and (pivot_range job edit)))).exists
  obtain ⟨cols,past,_⟩ := link
  have model : Cross.Model t (painted t I K) I job.x cols :=
    ⟨m.cert,m.pad,m.nest,⟨ov.nonempty,ov.streams,past.order,past.bounds⟩,m.strip⟩
  have unique := SpineBack.unique live.origin.choose_spec.1
  intro v mv ne row lk z mz ptr
  rcases past.assigned v mv row lk with no|⟨enabled,y,my,hit,pos,diff⟩
  · exact Word.noConfusion (no.symm.trans ptr)
  obtain ⟨l,r,cut⟩ := job.post.contiguous
  have mem : z ∈ spine job.x := by rw [cut];simp [mz]
  have eq : z = y := List.inj_on_of_nodup_map unique mem my (Word.ptr.inj (ptr.symm.trans hit))
  subst y
  have lane : v ∈ job.x.lane v.side := by
    obtain ⟨d,md⟩ : ∃ d, v ∈ job.x.lane d :=
      (List.mem_append.mp mv).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
    rwa [lane_side live.graph md]
  by_cases side : v.side = b
  · rw [side] at lane
    exact a.edited model lane ne enabled (span _ past z mz v pos)
  have other : v.side = (!b) := by cases e : v.side <;> rw [e] at side <;> cases b <;> first | rfl | contradiction
  rw [other] at lane diff
  have tag : z.polarity = b := by cases e : z.polarity <;> rw [e] at diff <;> cases b <;> first | rfl | contradiction
  exact a.reverse model cert pair mz lane enabled pos tag

theorem erase_runs (a : Saved job m.reg) (edit : PerturbedEdit I K b p xs J G flip)
    (avail : ∀ v ∈ job.x.all, v ≠ job.a.pivot → v.cache ∈ m.heap)
    (orig : Original job m.heap) :
    ∃ n, erase.Runs m n eraseCost m.size ∧ Erased job m.heap n.heap :=
  erase_of_complete a (a.complete edit) avail orig

theorem eraseCost_eq : eraseCost = 167107 := by
  have late_len (is : List (Fin 24)) :
      (is.flatMap fun i => (section_ i).map fun j => eastBank (PinUndo.out j)).length =
        35 * is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map]
      simp [section_];omega
  have total : bothSamples.length = 2984 := by
    rw [bothSamples,List.length_append,List.length_map,List.length_append,wing_len,wing_len,
      late_len,List.length_finRange]
    rfl
  rw [eraseCost,total,targets,List.length_map,List.length_finRange]

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish

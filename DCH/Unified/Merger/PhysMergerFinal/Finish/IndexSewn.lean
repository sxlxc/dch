module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexSealed
import Mathlib.Tactic

/-! Extract the physical graph components from the sewn hull. -/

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

variable {lost : List ℕ}

theorem Replayed.raw (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (search : Bridge.Searches job events div)
    (loss : ((x.cuts false ++ x.cuts true).flatMap Cut.ids ++ lost).Perm
      ((surviving job false ++ surviving job true).flatMap Cut.ids))
    (core : a'.core.keys = (ctx.bg.ext.keys ∪ (issued q c a').toFinset) \ lost.toFinset)
    (header : (a'.sewn D name).lookup c.plan.hull.root = some (headerRow x))
    (cache : ∀ v ∈ x.all, ∃ q, (a'.sewn D name).lookup v.cache = some q ∧
      rewind x v.cache q = cached v) :
    Raw x c.plan.hull.root (a'.installedTable tags) (a'.sewn D name) := by
  obtain ⟨uniq,cover⟩ := replay.inventory actual edit search loss
  have nd := (List.nodup_append.mp uniq).1
  have live := core.trans cover.symm
  exact ⟨nd,(a'.core_keys D name).trans live,header,
    fun v mv => replay.table_read actual edit old rim nd (a'.table_on_core live mv).1 mv,
    fun v mv => replay.table_link actual edit old (a'.table_on_core live mv).2 mv D name,cache⟩

theorem parts_of_raw
    (raw : Raw x root tab g) (hull : x.hull ⊆ x.all)
    (visible : ∀ᶠ t in levels, x.hull.map (Loc.eval t) = (painted t J G).visible)
    (lanes : ∀ d, Lane x (GraphRows.body x g) d)
    (resident : ∀ d, Resident x (GraphRows.body x g) d)
    (free : ∀ v ∈ x.all, v.incident = none)
    (shortcut : ∀ v ∈ x.all, ∀ i ∈ v.shortcut, i ∈ (x.cuts v.side).map Cut.addr) :
    Pieces x (GraphRows.body x g) := by
  refine ⟨lanes,resident,raw.unique_body,mapped_keys ..,hull,?_,free,shortcut⟩
  obtain ⟨t,e⟩ := visible.exists
  have nd : (x.hull.map (Loc.eval t)).Nodup := by
    rw [e]
    exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
  apply List.Nodup.map_on _ (List.Nodup.of_map _ nd)
  intro v mv z mz eq
  have names := raw.unique_body
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at names
  exact List.inj_on_of_nodup_map names.1.1.1.1 (hull mv) (hull mz) eq

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

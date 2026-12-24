module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FreeJoin
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationReplay
import Mathlib.Tactic

/-! Pin columns survive both archive index passes and the join. -/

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


variable {v : Loc} {word : Word} {g : Heap}

private theorem poked (m : Hull.Field g v.cache 8 word)
    (o : Option ℕ) (j : Fin 10) (val : Word) (off : (8 : Fin 10) ≠ j) :
    Hull.Field (updField g o j val) v.cache 8 word := by
  cases o
  · exact m
  exact m.keep (.inr off)

private theorem patched (m : Hull.Field g v.cache 8 word) (z : DisjointCoreBack.Ends)
    {j : Fin 10} (off : (8 : Fin 10) ≠ j) : Hull.Field (z.patch j g) v.cache 8 word := by
  unfold DisjointCoreBack.Ends.patch
  exact poked (poked (poked (poked (poked m _ _ _ (by decide)) _ _ _ (by decide)) _ _ _
    (by decide)) _ _ _ (by decide)) _ _ _ off

private theorem segmented {M : Layout} {P : ℕ → Prop} {j : Fin 10} {l : DisjointCoreBack.Segment}
    {us : List Reindex.Update} (audit : Audit M P l g j us) (stable : ¬M.mutable v.cache)
    (m : Hull.Field g v.cache 8 word) (off : (8 : Fin 10) ≠ j) :
    Hull.Field ((replaces l us).result j g) v.cache 8 word := by
  have same := (audit.only.keeps g).2 _ stable
  apply patched _ _ off
  change Hull.Field (Reindex.apply g us) v.cache 8 word
  unfold Hull.Field
  rw [same]
  exact m

theorem base_cache (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ job.data.all) : a'.run.base.lookup v.cache = job.ext.lookup v.cache := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  exact (a'.run.scrubbed.lanes actual edit mv).2.trans
    (ctx.batch.cache_after actual edit wl er a'.run.rebuilt mv)

variable {a'}
theorem Replayed.cache (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ job.data.all) (m : Hull.Field job.ext v.cache 8 word) :
    Hull.Field a'.join.t.heap v.cache 8 word := by
  obtain ⟨us,vs,done,e⟩ := replay.written
  have stable := replay.data.projection.no_lane actual edit a'.loc mv (.inr rfl)
  have start : Hull.Field a'.run.stage.heap v.cache 8 word := by
    unfold Hull.Field
    rw [replay.steady.2 _ stable,a'.base_cache actual edit mv]
    exact m
  rw [e]
  exact segmented done.east stable (segmented done.west stable start (by decide)) (by decide)

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

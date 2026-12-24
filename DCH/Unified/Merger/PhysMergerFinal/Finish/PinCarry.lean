module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinSource
import Mathlib.Tactic

/-! Locations not touched by the scan retain the pin of a surviving vertex sharing their cache. -/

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

theorem remains (job : Work root I J K G u b flip p xs h f src out)
    (m : v ∈ job.x.all) (ne : v ≠ job.a.pivot) : v ∈ job.data.all := by
  obtain ⟨d,md⟩ := Ticket.locate m
  apply inAll (b:=d)
  by_cases same : d = b
  · subst d
    obtain ⟨_,_,span,now⟩ := job.post.model.span
    rw [span] at md
    rw [now]
    simp only [List.mem_append,List.mem_cons] at md ⊢
    tauto
  have e : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rwa [e,job.post.model.other,←e]

theorem untouched {v : Loc} (interval : Interval x w) (_raw : Raw x root tab g)
    (_mv : v ∈ x.lane d) (_off : v ∉ w.clipped d) : v.cache ∉ w.touched.map Loc.cache := by
  simp [Window.touched,interval.clear]

theorem Replayed.carry (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab (w.clean (a'.sewn D name)))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (interval : Interval x w) (mv : v ∈ x.lane d) (off : v ∉ w.clipped d)
    {z : Loc} (mz : z ∈ job.x.lane d) (diff : z ≠ job.a.pivot) (eq : z.cache = v.cache)
    (lk : h.lookup z.cache = some row) :
    ∃ now, (w.clean (a'.sewn D name)).lookup v.cache = some now ∧ now 8 = row 8 := by
  rw [Window.clean,Wipe.off (untouched interval raw mv off),←eq]
  exact replay.sewn_cache actual edit old raw rim (remains job (inAll mz) diff)
    ⟨_,(job.post.cache _ (inAll mz) diff).trans lk,rfl⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TopSites
import Mathlib.Tactic

/-! The root after both installations contains the two archive lists and the surviving shortcut heads. -/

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


open TieBookWrapper (Row)
open ArchivePath

theorem top_prepared (a' : Body q c)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ r, a'.run.base.lookup root = some r ∧ (∀ j, staticHead j → r j = headerRow job.x j) ∧
      r 6 = front ((q.selected.low.left ++ q.selected.low.right).map Cut.addr) ∧
      r 7 = front ((q.selected.high.left ++ q.selected.high.right).map Cut.addr) := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  exact ctx.batch.top_columns actual edit wl er a'.run.rebuilt a'.run.scrubbed

theorem Replayed.top_installed (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (off : root ∉ x.bodyIds) :
    ∃ r, a'.join.t.heap.lookup root = some (writeHeads r (ArchivePath.archives x)) ∧
      (∀ j, staticHead j → r j = headerRow job.x j) ∧
      r 6 = front ((q.selected.low.left ++ q.selected.low.right).map Cut.addr) ∧
      r 7 = front ((q.selected.high.left ++ q.selected.high.right).map Cut.addr) := by
  obtain ⟨r,rd,fields⟩ := a'.top_prepared actual edit
  obtain ⟨us,vs,done,hp⟩ := replay.written
  have miss := ((show Legacy job.x root root from .inl rfl).clear
    actual edit a'.loc replay.data.projection).1
  refine ⟨_,hp ▸ ?_,fields⟩
  exact Previous.new_heads (head:=a'.fresh tags)
    (tail:=fun d => (ctx.bg.stock d).map SiteData.addr)
    replay.shape done miss off ((replay.steady.2 _ miss).trans rd)

open SpineCore.Init.Ends
theorem top_shortened (a' : Body q c)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) :
    a'.dst.lookup root = a'.join.t.heap.lookup root := by
  have legacy : Legacy job.x root root := .inl rfl
  have no (v) (mv : v ∈ job.data.all) := (legacy.index actual edit a'.loc mv).1
  have unchanged {d} {g : Heap} {t : Tip.Scratch} (step : Stationary.Tried job d g t) :
      t.heap.lookup root = g.lookup root := by
    rcases step.changes with eq|⟨c,mc,v,mv,eq⟩
    · rw [eq]
    have cp : root ≠ (tip d c).cache := by
      intro e
      exact legacy.no_cut mc (by rw [e];cases d <;> simp [Cut.ids,tip])
    have j : c.addr ≠ root := fun e => legacy.no_cut mc (e ▸ List.mem_cons_self)
    rw [eq,updField_lookup_ne _ _ (mt Option.some.inj (no v (in_all mv))),
      updField_lookup_ne _ _ (mt Option.some.inj j),Finmap.lookup_insert_of_ne _ cp]
  have diff (fl : flip = true) : root ≠ u p := by
    obtain ⟨v,mv,e⟩ := List.mem_map.mp (c.read.pivot_in actual fl)
    rw [←e]
    exact Ne.symm (no v mv)
  obtain ⟨l,t,lo,hi,eq⟩ := a'.shorten actual edit old
  rw [eq,detached_off diff,unchanged hi,unchanged lo]

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

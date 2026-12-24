module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexDomain
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexSewn
import Mathlib.Tactic

/-! The publication core contains precisely the live rows, after subtracting the two retired cut lists. -/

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

variable {st : Tip.Scratch}

private theorem tip_grows (ok : Stationary.Tried job d g st) :
    g.keys ⊆ st.heap.keys := by
  rcases ok.changes with e|⟨_,_,_,_,e⟩
  · exact e ▸ Finset.Subset.refl _
  rw [e,updField_keys,updField_keys]
  intro i m
  exact Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp m)))

theorem dst_keys (a' : Body q c)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b) :
    a'.dst.keys = a'.run.base.keys := by
  suffices a'.dst.keys = a'.join.t.heap.keys by
    rw [this,a'.run.keys,a'.run.scrubbed.keys]
  obtain ⟨l,r,lo,hi,eq⟩ := a'.shorten actual edit old
  refine Finset.eq_of_subset_of_card_le ?_ ?_ |>.symm
  · rw [eq,detached_keys]
    exact (tip_grows lo).trans (tip_grows hi)
  obtain ⟨k,_,exec,_,wr⟩ := a'.transition
  rw [wr,detached_keys]
  exact exec.output_size

abbrev lostCuts (q : Block.Routed r y events div initial final s a elapsed work) :=
  (q.selected.low.cs ++ q.selected.high.cs).flatMap Cut.ids

theorem core_domain (a' : Body q c)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (search : Bridge.Searches job events div) :
    a'.core.keys = (ctx.bg.ext.keys ∪ (issued q c a').toFinset) \ (lostCuts q).toFinset := by
  have domain : ctx.archive.keys = ((sta q ++ ctx.rows).flatMap SiteData.ids).toFinset := by
    rcases a'.origin with eq|⟨_,dom,_⟩
    · rw [eq]
      obtain ⟨g,sp,domain,_⟩ := archives edit search q.geo q.pass
      rw [heap_eq] at sp
      obtain rfl := same_right q.parts sp
      exact domain
    exact dom
  have rest := ctx.batch.residual_keys (sta:=sta q) (change:=ctx.rows)
    (plan:=c.plan) rfl a'.prepared a'.alloc domain
  have eq : a'.run.base.keys = (a'.ids.toFinset ∪ (ctx.wire.heap.keys \
      ((emitted events).map Event.slot).toFinset)) \ (lostCuts q).toFinset := by
    obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
    have l : lo = _ := a'.left
    have r : hi = _ := a'.right
    subst lo hi
    exact ctx.batch.allocation_keys actual edit wl er a'.run.rebuilt a'.run.scrubbed a'.alloc
  obtain ⟨more,split,tape⟩ := a'.tape
  have keep : a'.core.keys = a'.dst.keys \ more.keys := by
    rw [split.eq,Finmap.keys_union]
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_union,Finmap.mem_keys]
    exact ⟨fun m => ⟨.inl m,split.sep _ m⟩,fun m => m.1.resolve_right m.2⟩
  rw [keep,a'.dst_keys actual edit old,eq,Hull_boxes_keys tape]
  rw [issued,←rest]
  ext i
  simp only [Finset.mem_sdiff]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

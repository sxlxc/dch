module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Preloaded
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Proposal
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalIndex
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitLog
import Mathlib.Tactic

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

open BackPrep (Source storeReg)
variable {M : ℕ} (v : Fin M → Word)

open BackPrep (FreshSites)
open WireToBack
open BackChain (BackChainWidth)

theorem Routed.parts : Split q.pass.result.heap (CrossingWire.eventHeap (emitted events))
    q.selected.archive := by
  obtain ⟨_,_,p,sp⟩ := q.selected.passages.exists
  have same : q.pass.result.heap = p.result.heap := by
    have x := swapSplit q.pass.result.published.split
    have z := swapSplit p.result.published.split
    apply Finmap.ext_lookup
    intro i
    by_cases m : i ∈ div ∪ (job.ext ∪ f)
    · rw [Finmap.lookup_eq_none.mpr (x.sep _ m),Finmap.lookup_eq_none.mpr (z.sep _ m)]
    have e := x.eq.symm.trans z.eq
    simpa only [Finmap.lookup_union_right m] using congrArg (fun h : Heap => h.lookup i) e
  rw [same];exact sp

include q in
theorem Routed.geo : ∀ᶠ σ in levels, Emit.Occurrences events σ (painted σ I K) (painted σ J G) := by
  apply occurrence (a:=a) (target:=middle r) (elapsed:=elapsed) (s:=s) (y:=y) (div:=div)
    (initial:=initial) (final:=final) (work:=work)
  filter_upwards [q.selected.passages] with τ all
  obtain ⟨first,w,_⟩ := all
  exact ⟨first,⟨w⟩⟩

open CrossingWire (Item WireStore)
open DisjointCoreCreate Relabel

structure Context (q : Routed r y events div initial final s a elapsed work) where
  rows : List SiteData
  bg : Basis job
  book : Indexing.Old.Journal
  archive : Heap
  t : Store (16+16) 10
  base : Heap
  wire : WireStore
  post : Heap
  boxes : Heap
  items : List Item
  jobs : List Job
  batch : WiredBatch q.selected.low q.selected.high y events div archive t base wire post boxes items jobs bg
  owners : ∀ d, (bg.stock d).filterMap SiteData.owner = (job.data.archive d).filterMap SiteData.owner
  free : ∀ z ∈ sta q ++ rows, z.owner = none
  sound : ∀ z ∈ sta q ++ rows, Indexing.Sound z

/-- The ordinary, unexpanded pass issues no additional erasures. -/
def Context.original : Context q := by
  refine ⟨revised q,.original job,fun _ => .nil,q.selected.archive,q.selected.t,q.selected.base,
    q.selected.wire,q.selected.post,q.selected.boxes,q.selected.items,q.selected.jobs,q.selected.batch,
    fun _ => rfl,?_,Indexing.sound_pass q.pass⟩
  intro z sub
  have hit := q.pass.result.weave.1.perm.symm.subset sub
  have all {d rows} (steps : Follows d rows) : ∀ z ∈ rows.map Prod.snd, z.owner = none := by
    induction steps with
    | done => simp
    | step free _ ih => exact List.forall_mem_cons.mpr ⟨free,ih⟩
  exact all q.pass.result.follows _ hit

def Context.side (ctx : Context q) (d : Bool) :=
  ctx.bg.segment ctx.items (sta q) ctx.rows d

structure Records (q : Routed r y events div initial final s a elapsed work)
    (ctx : Context q := .original q) where
  left : q.selected.low.Input
  right : q.selected.high.Input
  lane : Fin 16 → Word
  inputs : Pair left right ⟨lane,ctx.wire.heap⟩
  west : FreshSites (ctx.side q false)
  east : FreshSites (ctx.side q true)
  wl : Fresh ctx.archive ctx.items b false (sta q) ctx.rows ctx.wire west
  er : Fresh ctx.archive ctx.items b true (sta q) ctx.rows ctx.wire east
  disjoint : List.Disjoint west.plain east.plain
  win : Hull.Window
  read : HullRead job win

def Records.plan {ctx : Context q} (c : Records q ctx) := proposal job events div ctx.jobs c.inputs c.west c.east c.win

theorem records (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    {l : q.selected.low.Input} {e : q.selected.high.Input} {lane : Fin 16 → Word}
    (pair : Pair l e ⟨lane,q.selected.wire.heap⟩) :
    ∃ c : Records q, c.left = l ∧ c.right = e ∧ c.lane = lane := by
  obtain ⟨w,r,wl,er,dis⟩ := q.selected.batch.fresh edit search q.geo q.pass q.parts
  obtain ⟨win,read⟩ := hull_window job edit
  exact ⟨⟨l,e,lane,pair,w,r,wl,er,dis,win,read⟩,rfl,rfl,rfl⟩

structure Provided (c : Records q) (j : Bool → LaneInputs M) (w : SpineBack.Window) : Prop where
  low : (j false).provided (signals q v) = c.left.feed
  high : (j true).provided (signals q v) = c.right.feed
  lanes : ∀ d, PointsTo (j d) (signals q v) w d
  fresh : w.fresh = feeds q.pass 2

def eraseArgs (M n : ℕ) : Fin n → Source (Space M) := fun _ => .nil

def destination (M : ℕ) : Fin R_spine_back → Source (Space M) :=
  append (append (policy M) (append (append
    (append (eraseArgs M BridgeWidth) (eraseArgs M CutWidth))
      (append (eraseArgs M 32) (eraseArgs M 32))) (eraseArgs M 32))) (eraseArgs M R_refresh)

theorem destination_eq :
    Dock.data (destination M) (signals q v) = clearDst (regs q) := by
  unfold destination R_spine_back R_back
  simp only [append_eq,policy_eq]
  rfl

def sourceArgs (b : Bool) (j : Bool → LaneInputs M) : Fin BackPrep.BackPrepWidth → Source (Space M) :=
  append (append (outer M b false) (outer M b true))
    (append (contour M) (append (lanePair j) (firstArg M 16 0)))

def backArgs (b : Bool) (j : Bool → LaneInputs M) : Fin BackChainWidth → Source (Space M) :=
  append (destination M) (append (sourceArgs b j) (append ((j false).route false) ((j true).route true)))

def loadArgs (b : Bool) (j : Bool → LaneInputs M) : Fin WireToBackWidth → Source (Space M) :=
  append (backArgs b j) (firstArg M 24 0)

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish

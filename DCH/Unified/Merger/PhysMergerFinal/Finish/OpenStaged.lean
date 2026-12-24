module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBackArgs
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRelay
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginContext
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeRecordWire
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


namespace Block.Opened
open EnclosedSpan.SweepEdges.SideRun
open EnclosedSpan.SweepEdges.SideRun.Board (Compact DeviceWidth)
open WingChain
open BackPrep (Source storeReg)
open ArchivePath (archives)
open FingerTree24Mut (Step)


variable {r : Frame (A Width)} (q : Routed r y events div initial final s a elapsed work)
  (sc : Margin.Scope job) (device : Fin DeviceWidth → Word) (pads : Fin 3072 → Word)
  (ctx : Context q) (left right : Bool)


open Retiring WireToBack Before
open BackChain (BackChainWidth)
variable {P : Invariant} {D : Directory} {k A n fr ph : ℕ} {u' : Name}
  {j : Bool → LaneInputs Width} {w : SpineBack.Window}
  (c : Records q ctx)

theorem staging (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (memo : Remembered h (u p) root (savedHull r))
    (search : Bridge.Searches job events div)
    (pub : Before.Publication P D k fr ph job u' c.plan w)
    (ok : Supplied q sc device pads ctx c j w)
    (recorded : pub.recorded = sc.recorded) (entry : n ≤ fr + ph + A*units I J xs)
    (commit : Repair.PreparedCommit pub.run.log pub.run.book flip c.win.pre
      (ctx.registers q) pub.run.t.heap pub.committed)
    (accept : pub.setup.accepts (pinNotes q (device ∘ Board.tabs left right))) :
    ∃ st : Before.Staged P D k A n job (emitted events) ctx.wire ctx.items
      (Dock.data (backArgs b left right j) (liveWords q sc device pads)), st.pub.setup.code = pub.setup.code := by
  obtain ⟨_,boxes,_⟩ := ctx.batch.propose actual edit c.inputs c.wl c.er search c.win
  obtain ⟨lo,hi⟩ := ctx.batch.fresh_ready actual edit c.inputs c.wl c.er c.disjoint
  let pins := device ∘ Board.tabs left right
  exact ⟨⟨c.plan,w,u',fr,ph,entry,pub,rfl,boxes,c.lane,c.inputs.l,c.inputs.r,rfl,rfl,
    c.west,c.east,c.wl.crossing,c.er.crossing,lo,hi,rfl,withPins q pins ctx,
    withPins_prepared q pins commit,by rw [withPins_service]; exact accept,reserves,
    by rw [recorded];exact back_eq q sc device pads ctx left right c memo pub ok⟩,rfl⟩

theorem wire {rows : List SiteData}
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (planned : Margin.Prepared q sc (archive:=archive) actual edit ctx rows (device ∘ Board.journal))
    (memo : Remembered h (u p) root (savedHull r))
    (search : Bridge.Searches job events div)
    (pub : Before.Publication P D k fr ph job u' c.plan w)
    (ok : Supplied q sc device pads ctx c j w)
    (recorded : pub.recorded = sc.recorded) (entry : n ≤ fr + ph + A*units I J xs)
    (commit : Repair.PreparedCommit pub.run.log pub.run.book flip c.win.pre
      (ctx.registers q) pub.run.t.heap pub.committed)
    (accept : pub.setup.accepts (pinNotes q (device ∘ Board.tabs left right))) :
    Before.WireInput P D k A n job
      ⟨Dock.data (upload (backArgs b left right j)) (liveWords q sc device pads),sc.recorded.heap⟩
      pub.setup.code := by
  have batch := ctx.batch
  have init : sc.recorded.heap = div ∪ (CrossingWire.eventHeap (emitted events) ∪
      wireFrame ctx.archive ctx.base f) := planned.heap.symm.trans batch.scrub.after_.eq
  have parts := staging q sc device pads ctx left right c actual edit memo search pub ok recorded entry commit accept
  unfold liveWords at parts ⊢
  have eq := upload_eq q (issued sc device pads) sc.recorded.heap (backArgs b left right j) init
  refine ⟨emitted events,div,wireFrame ctx.archive ctx.base f,_,eq,batch.input,
    ctx.wire,ctx.post,ctx.boxes,ctx.items,?_,batch.after_,parts⟩
  have size : ctx.bg.capacity y.size ctx.t.size = sc.recorded.size := by
    rw [planned.places]
    change ctx.t.heap.keys.card = sc.recorded.heap.keys.card
    rw [planned.heap]
  have run := batch.run
  rw [size] at run
  exact run

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish

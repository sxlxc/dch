module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPairPorts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDest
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


variable {r : Frame (3+N)} (q : Routed r y events div initial final s a elapsed work)
  (sc : Margin.Scope job) (device : Fin DeviceWidth → Word) (pads : Fin 3072 → Word)
  (ctx : Context q) (left right : Bool)


open Retiring WireToBack
open BackChain (BackChainWidth)

def destination (left right : Bool) : Fin R_spine_back → Source (Space Width) :=
  append (append (policies left right) (append (append
    (append (eraseArgs Width BridgeWidth) (eraseArgs Width CutWidth))
      (append (eraseArgs Width 32) (eraseArgs Width 32))) (eraseArgs Width 32))) (eraseArgs Width R_refresh)

theorem destination_eq (book : ctx.book = device ∘ Board.journal) :
    Dock.data (destination left right) (liveWords q sc device pads) =
      clearDst (withPins q (device ∘ Board.tabs left right) ctx) := by
  unfold destination R_spine_back R_back
  rw [append_eq,append_eq,policies_eq q sc device pads ctx left right book]
  simp only [append_eq]
  rfl

def backArgs (b left right : Bool) (j : Bool → LaneInputs Width) : Fin BackChainWidth → Source (Space Width) :=
  append (destination left right)
    (append (headerArgs b j) (append ((j false).route false) ((j true).route true)))

variable {P : Invariant} {D : Directory} {k fr ph : ℕ} {u' : Name}
  {j : Bool → LaneInputs Width} {zs : List SiteData} {w : SpineBack.Window}

structure Supplied (c : Records q ctx) (j : Bool → LaneInputs Width) (w : SpineBack.Window) : Prop where
  journal : ctx.book = device ∘ Board.journal
  stock : ctx.bg.stock = sc.data.archive
  low : (j false).provided (liveWords q sc device pads) = c.left.feed
  high : (j true).provided (liveWords q sc device pads) = c.right.feed
  lanes : ∀ d, PointsTo (j d) (liveWords q sc device pads) w d
  post : w.right = sc.r
  edges : ∃ zs : List SiteData, w.fresh = zs.map SiteData.addr ∧ Board.ports.Reads device ctx.rows zs

theorem back_eq (c : Records q ctx) (memo : Remembered h (u p) root (savedHull r))
    (pub : Before.Publication P D k fr ph job u' c.plan w)
    (ok : Supplied q sc device pads ctx c j w) :
    Apart id (Dock.data (backArgs b left right j) (liveWords q sc device pads))
      (backInput (w:=w) (p:=c.plan) c.inputs.l c.inputs.r sc.recorded
        c.west c.east (withPins q (device ∘ Board.tabs left right) ctx) reserves).reg := by
  obtain ⟨_,fresh,edges⟩ := ok.edges
  have west := work_eq q (issued sc device pads) false c.left (j false) ok.low ctx.wire.heap
  have east := work_eq q (issued sc device pads) true c.right (j true) ok.high c.inputs.l.output.heap
  change _ = (c.left.work ctx.wire.heap).reg at west
  change _ = (c.right.work _).reg at east
  rw [← c.inputs.left.bank] at west
  rw [← c.inputs.right.bank] at east
  rw [backArgs,append_eq,append_eq,append_eq,destination_eq q sc device pads ctx left right ok.journal,
    header_eq q sc device pads ctx c memo pub ok.lanes ok.post fresh edges ok.stock,liveWords,west,east]
  exact ready_eq (p:=c.plan) w _ _ _ _ _ (withPins q (device ∘ Board.tabs left right) ctx)

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish

module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBackArgs
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSequence
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardWords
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


def startLimit (b left : Bool) (v : Loc) (word : Word) (d : Bool) : Word :=
  if d = b then .ptr v.addr else if left then word else .nil

def inputs (b left d : Bool) : LaneInputs Width :=
  {limit := if d = b then walked Width false else if left then
    .copy (selectIx (Fin.castAdd Room (1 : Fin 3072))) else .nil}

variable {r : Frame (A Width)} (q : Routed r y events div initial final s a elapsed work)
  (sc : Margin.Scope job) (device : Fin DeviceWidth → Word) (pads : Fin 3072 → Word)
  (ctx : Context q) (left : Bool) {w : SpineBack.Window}

theorem prefix_read :
    liveWords q sc device pads (selectIx (Fin.castAdd Room (1 : Fin 3072))) = pads 1 :=
  (select_eq q sc device pads _).trans (Banks.left_reg ..)

theorem points (dirt : ∀ d, w.dirty d = [])
    (limit : w.limit = startLimit b left a.left (pads 1))
    (west : ∀ v : Fin Width → Word, (walked Width false).value (signals q v) = .ptr a.left.addr)
    (d : Bool) : PointsTo (inputs b left d) (liveWords q sc device pads) w d := by
  refine ⟨?_,?_⟩
  · rw [dirt]
    rfl
  rw [limit]
  by_cases m : d = b
  · simp only [inputs,startLimit,m,ite_true]
    exact west _
  simp only [inputs,startLimit,ite_eq_right m]
  cases left
  · rfl
  exact prefix_read q sc device pads

theorem supply {us L R vs : List SiteData} (c : Records q ctx)
    (low : c.left = q.selected.low.blank) (high : c.right = q.selected.high.blank)
    (book : ctx.book = device ∘ Board.journal)
    (stock : ctx.bg.stock = sc.data.archive)
    (edge : Board.ports.Reads device ctx.rows (L ++ q.pass.result.fresh.map Prod.snd ++ R))
    (post : sc.r = vs.map SiteData.addr)
    (sw : w.sites = expandedSlice q us L R vs)
    (dirt : ∀ d, w.dirty d = [])
    (limit : w.limit = startLimit b left a.left (pads 1))
    (west : ∀ v : Fin Width → Word, (walked Width false).value (signals q v) = .ptr a.left.addr) :
    Supplied q sc device pads ctx c (inputs b left) w := by
  refine ⟨book,stock,?_,?_,points q sc device pads left dirt limit west,?_,_,?_,edge⟩
  · rw [low]
    rfl
  · rw [high]
    rfl
  · rw [Window.right,sw,post]
    exact Indexing.refresh_addr _ _
  rw [Window.fresh,sw]
  exact Indexing.refresh_addr _ _

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish

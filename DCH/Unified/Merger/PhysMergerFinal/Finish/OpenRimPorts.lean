module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenInputs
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


def boundaries (b d : Bool) : Fin 8 → Source (Space Width) :=
  ![.copy (if d = b then portIx Board.ports.eFirst else origin Width (scanIx 2)),
    .copy (if d = b then portIx Board.ports.eLast else origin Width (scanIx 5)),
    .nil,.nil,.nil,.copy (edgeIx (if d then 4 else 3)),.copy (origin Width (argIx 31)),.nil]

theorem first_eq (xs : List SiteData) : beginAt xs = front (xs.map SiteData.addr) := by
  rw [beginAt,front,List.head?_map]

theorem last_eq (xs : List SiteData) : endAt xs = optPtr (xs.map SiteData.addr).getLast? := by
  rw [endAt,List.getLast?_map]

variable {zs : List SiteData}

theorem boundaries_eq (d : Bool) (edges : Board.ports.Reads device ctx.rows zs)
    (stock : ctx.bg.stock = sc.data.archive) :
    Dock.data (boundaries b d) (liveWords q sc device pads) =
      BackPrep.segmentPorts (ctx.side q d) ((plainSide b d (sta q) ctx.rows).map SiteData.addr) [] := by
  funext i
  fin_cases i
  · change liveWords q sc device pads
      (if d = b then portIx Board.ports.eFirst else origin Width (scanIx 2)) =
      front ((plainSide b d (sta q) ctx.rows).map SiteData.addr)
    rw [plainSide]
    split
    · exact (port_eq q sc device pads _).trans (edges.first.trans (first_eq _))
    exact (earlier q (issued sc device pads) _).trans (q.stamp 2)
  · change liveWords q sc device pads
      (if d = b then portIx Board.ports.eLast else origin Width (scanIx 5)) =
      optPtr ((plainSide b d (sta q) ctx.rows).map SiteData.addr).getLast?
    rw [plainSide]
    split
    · exact (port_eq q sc device pads _).trans (edges.last.trans (last_eq _))
    exact (earlier q (issued sc device pads) _).trans (q.stamp 5)
  · rfl
  · rfl
  · rfl
  · change liveWords q sc device pads (edgeIx (if d then 4 else 3)) =
      optPtr ((ctx.bg.stock d).map SiteData.addr).head?
    rw [edge_eq,stock]
    cases d <;> rfl
  · exact (earlier q (issued sc device pads) _).trans q.rootReg
  rfl

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish

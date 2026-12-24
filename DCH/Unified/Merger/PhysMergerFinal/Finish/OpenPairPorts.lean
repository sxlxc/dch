module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRimPorts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeRecordValues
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


open Retiring
variable {zs : List SiteData} {w : SpineBack.Window}

def lanePorts (j : Bool → LaneInputs Width) : Fin BackPrep.WindowWidth → Source (Space Width) :=
  let a := laneArgs (j false) false
  let c := laneArgs (j true) true
  ![.copy (savedIx 6),.copy (savedIx 7),.copy (edgeIx 5),
    .copy (portIx Board.ports.sFirst),.copy (portIx Board.ports.sLast),.nil,
    a 0,a 1,a 2,a 3,a 4,a 5,c 0,c 1,c 2,c 3,c 4,c 5]

theorem lanePorts_eq (j : Bool → LaneInputs Width)
    (supply : ∀ d, PointsTo (j d) (liveWords q sc device pads) w d)
    (mid : ∀ d, (w.cuts d).mid.map Loc.addr = (picked q d).vs.map Loc.addr)
    (post : w.right = sc.r) (fresh : w.fresh = zs.map SiteData.addr)
    (edges : Board.ports.Reads device ctx.rows zs) :
    Dock.data (lanePorts j) (liveWords q sc device pads) = BackPrep.windowPorts w sc.recorded := by
  have l := lane_eq q (issued sc device pads) false (j false) (supply _) (mid _)
  have h := lane_eq q (issued sc device pads) true (j true) (supply _) (mid _)
  funext i
  fin_cases i
  · exact saved_eq q sc device pads 6
  · exact saved_eq q sc device pads 7
  · refine (edge_eq q sc device pads 5).trans ?_
    change front sc.r.tail = front (w.sites.post.tail.map SiteData.addr)
    rw [← post,SpineBack.Window.right]
    cases w.sites.post <;> rfl
  · refine (port_eq q sc device pads _).trans (edges.front.trans ((first_eq _).trans ?_))
    exact congrArg front fresh.symm
  · refine (port_eq q sc device pads _).trans (edges.back.trans ((last_eq _).trans ?_))
    exact congrArg (fun ys => optPtr ys.getLast?) fresh.symm
  · rfl
  · exact congrFun l 0
  · exact congrFun l 1
  · exact congrFun l 2
  · exact congrFun l 3
  · exact congrFun l 4
  · exact congrFun l 5
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3
  · exact congrFun h 4
  · exact congrFun h 5

def headerArgs (b : Bool) (j : Bool → LaneInputs Width) :
    Fin BackPrep.BackPrepWidth → Source (Space Width) :=
  append (append (boundaries b false) (boundaries b true))
    (append (contour Width) (append (lanePorts j) (firstArg Width 16 0)))

variable {P : Invariant} {D : Directory} {k fr ph : ℕ} {u' : Name}
  {j : Bool → LaneInputs Width}

theorem header_eq (c : Records q ctx) (memo : Remembered h (u p) root (savedHull r))
    (pub : Before.Publication P D k fr ph job u' c.plan w)
    (supply : ∀ d, PointsTo (j d) (liveWords q sc device pads) w d)
    (post : w.right = sc.r) (fresh : w.fresh = zs.map SiteData.addr)
    (edges : Board.ports.Reads device ctx.rows zs)
    (stock : ctx.bg.stock = sc.data.archive) :
    Dock.data (headerArgs b j) (liveWords q sc device pads) =
      clearSrc c.plan w sc.recorded c.west c.east := by
  have mid : ∀ d, (w.cuts d).mid.map Loc.addr = (picked q d).vs.map Loc.addr := by
    intro d
    cases d
    · exact pub.west.trans (congrArg (List.map Loc.addr) c.inputs.left.plan.1)
    exact pub.east.trans (congrArg (List.map Loc.addr) c.inputs.right.plan.1)
  have lanes := lanePorts_eq q sc device pads ctx j supply mid post fresh edges
  have hull := contour_eq q (issued sc device pads) c.read memo
  unfold headerArgs clearSrc
  rw [append_eq,append_eq,append_eq,append_eq,boundaries_eq q sc device pads ctx false edges stock,
    boundaries_eq q sc device pads ctx true edges stock,lanes,liveWords,hull,one_word,c.wl.plain,c.er.plain]
  rfl

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish

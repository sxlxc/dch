module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Restore
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseWholeRun
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCharge
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TagInvariant
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ServicePath
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeMode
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
open GuardWindow.Queue (Ticket)
open SpineCore.Init
open MergerCharges
open TieBookWrapper (Mem)
set_option maxRecDepth 4096


namespace Before

def weight := 2 * Selective.speed + Fuse.Machine.rate
def price := 47 + 8 * weight

/-- Publication before the shortcut sweep. Reserve the estimated refresh cost and
the cost of each site on the sweep, allowing the measured run to use more. -/
structure Publication (P : Invariant) (d : Directory) (k front phase : ℕ)
    {root : ℕ} {I J : Inputs} {K G : Finset Point}
    {u : Name} {side flip : Bool} {q : Point} {L : List Point}
    {h f : Heap} {s out : Start.Memory}
    (job : Start.Work root I J K G u side flip q L h f s out)
    (u' : Name) (p : Plan) (w : SpineBack.Window) where
  run : Join p
  committed : Heap
  recorded : ArchivePath.State
  outer : Heap
  hand : Handoff w recorded root outer p.frame
  rootAt : p.hull.root = root
  events : ∀ᶠ t in levels, ScheduleAt p.events t (painted t I K) (painted t J G)
  core : Heap
  tracks : Tracks p.x (installed p.jumps p.jobs) core
  tape : ∃ g, Split committed core g ∧ Hull.Boxes f g p.jobs
  y : Data
  base : Heap
  placed : Heap
  tab : IncidentTable
  repair : Mounted d I J K G q u u' p y base
  placement : Placement base placed y.all.toFinset tab
  slots : ∀ v ∈ y.all, OwnerSlots y v (tab v)
  setup : Repair.Prepared y tab w J G root placed
    (p.hull.heap (values d J G u') (delivered I J q) core)
  start : Selective.Starts y w J G
  local_ : Selective.Local y w J G
  live : LiveGraph y root base placed tab
  logic : BareLogical y J G u'
  guard : Guarded y J G
  tags : TaggedCuts y
  tips : ∀ b, SpineFront.HistoricalTips y J G b
  free : y.Unanchored
  empty : ∀ d i dir, y.jump d i dir = none
  clean : DisjointCoreCreate.Boundaries y
  pack : MaskData job y setup.masks
  west : (w.cuts false).mid.map Loc.addr = p.left.vs.map Loc.addr
  east : (w.cuts true).mid.map Loc.addr = p.right.vs.map Loc.addr
  slabs : p.left.space + p.right.space ≤ 6*C_back*(volume I+L.length)
  paid : front+phase+prep p+(p.work run.rs (delivered I J q).length+1)+
    (P.pricing.balance J G y + price*w.sites.mid.length + Selective.work w) ≤
    k+(C_back+P.pricing.rate)*units I J L
  energy : Fuse.energy y ≤ Fuse.energy job.x + L.length
  order : spine y = w.sites.full
  schedule : ∀ {h'}, Fuse.Ready J G u' root y h' → Fuse.ScheduleOK J G job.x y w.sites.mid
  solid : (∀ z ∈ job.x.both, Normal.Firm z.handle z.storage) →
    ∀ z ∈ y.both, Normal.Firm z.handle z.storage

variable {P : Invariant} {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k front phase : ℕ} {h f : Heap} {w : SpineBack.Window} {s out : Start.Memory}
  {job : Start.Work root I J K G u side flip q L h f s out}
variable (a : Publication P d k front phase job u' p w)

namespace Publication
include a

theorem readyAt (edit : PerturbedEdit I K side q L J G flip) :
    IndexedHull.Input flip p.x (installed p.jumps p.jobs) p.hull p.jobs (values d J G u') (delivered I J q) a.committed a.core f := by
  obtain ⟨ready,one⟩ := a.repair.ready edit
  have graph := a.repair.graph
  rw [a.rootAt] at graph
  have path := IndexedHull.prepared_path graph a.placement a.logic a.slots
    a.repair.contour a.repair.index.retained.nodes a.setup a.tracks
  have low := readLow a.setup.incoming.normalized.toMask
  have first := placedLow a.repair.graph a.placement
  have back := unsew p.hull (values d J G u') (delivered I J q) a.core
  exact ⟨path,a.tracks,a.tape,
    back.ready (a.setup.frame.low.ready (low.ready (first.ready ready))),one⟩

theorem runCore (edit : PerturbedEdit I K side q L J G flip) (regs : Fin R_core → Word)
    (commit : Repair.PreparedCommit a.run.log a.run.book flip p.hull.pre regs a.run.t.heap a.committed) :
    ∃ t, (Repair.body flip).Runs (p.input regs) t
      (p.work a.run.rs (delivered I J q).length + Repair.overhead + 7*(delivered I J q).length) (p.size+(delivered I J q).length) ∧
      t.reg rootPort = .ptr root ∧ t.reg ∘ Repair.access = regs ∘ Repair.serviceSlot ∧ Delivery flip (values d J G u') (delivered I J q)
        t.heap (p.hull.heap (values d J G u') (delivered I J q) a.core) f (t.reg zero) := by
  obtain ⟨t,go,dir,words,out⟩ := Repair.body_runs a.run.runs commit (a.readyAt edit)
  exact ⟨t,go,dir.trans (congrArg Word.ptr a.rootAt),words,out⟩

end Publication
end Before

end DCH.Unified.Merger.PhysMergerFinal.Finish

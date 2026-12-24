module
public import DCH.Unified.Merger.DisjointCoreBack.Rerouted
public import DCH.Unified.Merger.DisjointCoreBack.Sites
public import DCH.Unified.Merger.DisjointCoreBack.Renew
public import DCH.Unified.Merger.DisjointCoreBack.HullRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open GuardWindow GuardWindowBridge Schedule Queue DisjointCoreFront

structure Plan where
  start : Mem
  frame : Heap
  phy : Heap
  x : Data
  jumps : Bypasses
  jobs : List Job
  events : List Event
  left : Slab.Plan
  right : Slab.Plan
  west : Segment
  east : Segment
  hull : Hull.Window

structure Bridged (p : Plan) (qs : List Ticket) (rs : List SearchResult) (h : Heap) : Prop where
  rows : ∃ g ids, Rerouted p.events p.frame g qs rs ∧ BoundJobs p.x p.frame p.jobs (qs.zip rs) ∧
    Tracks p.x (installed p.jumps p.jobs) h ∧ ∃ tab, JobTable p.x g tab p.jobs ∧ Inserted tab p.x g h p.jobs ids

structure CutInput (l r : Slab.Plan) (h f : Heap) : Prop where
  left : Slab.Ready l h f
  right : ∀ u, Slab.Result l 6 f u → ∃ b, Slab.Ready r u b

structure WithCuts (p : Plan) (qs : List Ticket) (rs : List SearchResult) (g : Heap) : Prop where
  rows : ∃ h f, Bridged p qs rs h ∧ CutInput p.left p.right h f ∧ Renewed p.left p.right f g

def Plan.count (p : Plan) := p.west.fresh.length+p.east.fresh.length
def Plan.size (p : Plan) := p.start.size+2*p.events.length+p.left.space+p.right.space
def Plan.clock (p : Plan) (rs : List SearchResult) :=
  queueWork p.events.length rs+69*p.events.length+2+1+(p.left.cost+1+p.right.cost)

structure Joined (p : Plan) (qs : List Ticket) (rs : List SearchResult) (H : Heap) : Prop where
  rows : ∃ g l r, WithCuts p qs rs g ∧ Segment.Ready l g ∧ Segment.Ready r (l.result 4 g) ∧
    siteArgs l r = siteArgs p.west p.east ∧ l.fresh.length+r.fresh.length = p.count ∧ H = siteHeap l r g

structure Stages (p : Plan) where
  queue : QueueInput p.start p.events p.frame p.phy
  tracks : Tracks p.x p.jumps p.frame
  wire : Wiring p.x p.frame p.events p.jobs
  cuts : ∀ qs rs h, Bridged p qs rs h → ∃ f, CutInput p.left p.right h f
  sites : ∀ qs rs g, WithCuts p qs rs g → ∃ l r, Segment.Ready l g ∧ Segment.Ready r (l.result 4 g) ∧
    siteArgs l r = siteArgs p.west p.east ∧ l.fresh.length+r.fresh.length = p.count

abbrev BridgeWidth := QueueWidth+18
abbrev CutWidth := Slab.Width+Slab.Width
abbrev StageWidth := (BridgeWidth+CutWidth)+64
def rebuild := Banks.join repairBridges renewShortcutsCoreRoutine (Fin.castAdd _ (Fin.castAdd _ 8))
def joinSites := Banks.join rebuild spliceSitesCoreRoutine (Fin.castAdd 32 (Fin.castAdd 16 8))

def Plan.initialize (p : Plan) := Banks.store
  (repairArgs p.start p.jobs).reg (renewArgs p.left p.right) p.start.heap
def Plan.args (p : Plan) := Banks.store p.initialize.reg (siteArgs p.west p.east) p.start.heap

variable {p : Plan}

theorem rebuild_runs (a : Stages p) :
    ∃ t qs rs, rebuild.Runs p.initialize t (p.clock rs) p.size ∧ WithCuts p qs rs t.heap := by
  obtain ⟨u,g,qs,rs,ids,go,done,ports,tracks,ins⟩ := repairBridges_runs a.queue a.tracks a.wire
  have w : Bridged p qs rs u.heap := ⟨g,ids,done.reroute,ports,tracks,ins⟩
  obtain ⟨f,cut⟩ := a.cuts _ _ _ w
  obtain ⟨t,next_,out⟩ := renewShortcutsCoreRoutine_runs cut.left cut.right
  have sz : u.heap.keys.card ≤ p.start.size + 2*p.events.length := go.output_size
  exact ⟨_,qs,rs,(Banks.runs (Fin.castAdd _ (Fin.castAdd _ 8)) go next_).mono le_rfl
    (by unfold Plan.size;omega),⟨_,_,w,cut,out⟩⟩

theorem joinSites_runs (a : Stages p) :
    ∃ t qs rs, joinSites.Runs p.args t (p.clock rs+1+(173*p.count+51)) p.size ∧
      Joined p qs rs t.heap := by
  obtain ⟨u,qs,rs,go,out⟩ := rebuild_runs a
  obtain ⟨l,r,left,right,eq,c⟩ := a.sites _ _ _ out
  obtain ⟨t,run,done,_⟩ := spliceSitesCoreRoutine_runs left right
  rw [eq,c] at run
  exact ⟨_,qs,rs,(Banks.runs (Fin.castAdd 32 (Fin.castAdd 16 8)) go run).mono le_rfl
    (max_le le_rfl go.output_size),⟨_,_,_,out,left,right,eq,c,done⟩⟩

end DCH.Unified.Merger.DisjointCoreBack

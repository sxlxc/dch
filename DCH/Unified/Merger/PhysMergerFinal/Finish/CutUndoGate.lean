module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexUnique
public import DCH.Unified.Merger.SpineFront.GuardPacket
import Mathlib.Tactic

/-! Detect the obsolete shortcut from the three pre-splice tags and the packet survival bit. -/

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

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

open SpineFront ArchivePath TaggedLane CutList Extract Crossing Sweep
namespace CutUndo

variable {base old owned beforeHeap ext dst : Heap} {us : List Loc}
  {z : Loc} {lo hi : Loc} {rows : List (Bool × SiteData)} {ls rg : List ℕ}
  {mk : Anchors} {s₀ : SpineFront.Machine} {ws : Port → Word}

open FingerTree24Mut (Step)

variable {c : Cut} {m n : Store 80 10} {id : Fin 24}

def gate (l mid r top : Word) :=
  if mid = l then .nil else if mid = r then .nil else if top = .scalar 1 then .nil else mid

def skip (job : Work root I J K G u b flip p xs h f src out) :=
  gate (optPtr job.lo.shortcut) (optPtr job.a.pivot.shortcut) (optPtr job.hi.shortcut)
    (.scalar (if packetAlive job.x b job.a flip xs then 1 else 0))

theorem candidates (actual : Start.Built job) :
    job.t.reg (SpineFront.arg 131) = optPtr job.lo.shortcut ∧
    job.t.reg (SpineFront.arg 132) = optPtr job.a.pivot.shortcut ∧
    job.t.reg (SpineFront.arg 133) = optPtr job.hi.shortcut := by
  obtain ⟨_,_,edited,_,_,eq⟩ := actual
  obtain ⟨v,_,_,_,_,_,q,_,_,_,_,same,_⟩ := edited.trace
  change (core (frontBase job.t)).reg 131 = _ ∧ (core (frontBase job.t)).reg 132 = _ ∧
    (core (frontBase job.t)).reg 133 = _
  rw [eq]
  exact ⟨(congrFun same (main 131)).trans q.candidates.west,
    (congrFun same (main 132)).trans q.candidates.center,
    (congrFun same (main 133)).trans q.candidates.east⟩

theorem report (actual : Start.Built job) :
    job.t.reg (SpineFront.arg 119) = .scalar (if packetAlive job.x b job.a flip xs then 1 else 0) := by
  obtain ⟨_,_,edited,_,_,eq⟩ := actual
  obtain ⟨v,_,_,_,_,_,q,_,_,_,_,same,_⟩ := edited.trace
  change (core (frontBase job.t)).reg 119 = _
  rw [eq]
  exact (congrFun same (main 119)).trans q.report

theorem cut_lane {d' : Bool} {c' : Cut} (graph : Graph x root base)
    (mc : c ∈ x.cuts d) (mc' : c' ∈ x.cuts d') (e : c.addr = c'.addr) : d = d' ∧ c = c' := by
  have nd := graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have cut := (Cut.addr_sub _).nodup nd.2.1.2.1
  have same := List.inj_on_of_nodup_map cut (Cut.both mc) (Cut.both mc') e
  refine ⟨?_,same⟩
  rw [List.map_append,List.nodup_append] at cut
  cases d <;> cases d' <;> try rfl
  · exact (cut.2.2 _ (List.mem_map_of_mem mc) _ (List.mem_map_of_mem mc') e).elim
  exact (cut.2.2 _ (List.mem_map_of_mem mc') _ (List.mem_map_of_mem mc) e.symm).elim

theorem gate_iff (job : Work root I J K G u b flip p xs h f src out) (i : ℕ) :
    skip job = .ptr i ↔ job.a.pivot.shortcut = some i ∧ job.a.pivot.shortcut ≠ job.lo.shortcut ∧
      job.a.pivot.shortcut ≠ job.hi.shortcut ∧ packetAlive job.x b job.a flip xs = false := by
  have inj (a b) : optPtr a = optPtr b ↔ a = b := by cases a <;> cases b <;> simp [optPtr]
  have hit (a) : optPtr a = .ptr i ↔ a = some i := by cases a <;> simp [optPtr]
  unfold skip gate
  cases alive : packetAlive job.x b job.a flip xs <;>
    simp [inj,ite_eq_iff,hit]
  tauto

theorem bypass (_actual : Start.Built job) (_edit : PerturbedEdit I K b p xs J G flip)
    (_old : SpineFront.HistoricalTips job.x I K b) (mc : c ∈ job.x.cuts d) :
    skip job ≠ .ptr c.addr ↔ c ∈ surviving job d := by
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨_,_,_,live,_⟩ := post.input
  constructor
  · intro no
    apply retained_mem.mpr
    refine ⟨mc,?_⟩
    rintro rfl gone
    obtain ⟨_,owner,_,left,right,miss⟩ := Finset.mem_filter.mp gone
    exact no ((gate_iff job _).mpr ⟨owner,left,right,miss⟩)
  intro survives hit
  obtain ⟨center,left,right,miss⟩ := (gate_iff job _).mp hit
  obtain ⟨pre,tail,span,_⟩ := job.post.model.span
  have pivot : job.a.pivot ∈ job.x.lane b := by simp [span]
  have at_ := live.graph.shortcut _ (inAll pivot) _ center
  rw [lane_side live.graph pivot] at at_
  obtain ⟨q,mq,eq⟩ := List.mem_map.mp at_
  have same := (cut_lane live.graph mc mq eq.symm).1
  subst d
  obtain ⟨_,alive⟩ := retained_mem.mp survives
  exact alive rfl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mc,center,by rw [center];simp,
    left,right,miss⟩)

end CutUndo

end DCH.Unified.Merger.PhysMergerFinal.Finish

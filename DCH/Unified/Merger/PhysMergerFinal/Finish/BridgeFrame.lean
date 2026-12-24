module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Caller
public import DCH.Unified.Merger.DisjointCoreBack.Protected
import Mathlib.Tactic

/-! Split out the caller and the entire divider tape after the back stages have updated other rows. -/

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

def Watch (plan : Plan) (f : Heap) (i : ℕ) := Protected plan i ∨ i ∈ f

theorem PreservedFrame.split (frame : PreservedFrame plan f)
    (prep : Prepared plan) (done : Bridged plan qs rs finalHeap)
    (same : ∀ i, Watch plan f i → i ∈ finalHeap → k.lookup i = finalHeap.lookup i) :
    ∃ core, Tracks plan.x (installed plan.jumps plan.jobs) core ∧
      ∃ more, Split k core more ∧ Hull.Boxes f more plan.jobs := by
  obtain ⟨rows,tape,inc⟩ := prep.tape done
  have box : Contains rows k := by
    intro i r rd
    have m : i ∈ plan.jobs.map Job.box := by
      rw [prep.box_ids,←List.mem_toFinset,←tape.domain,Finmap.mem_keys]
      exact Finmap.mem_of_lookup_eq_some rd
    have read := inc _ _ rd
    exact (same _ (.inl (.inr m)) (Finmap.mem_of_lookup_eq_some read)).trans read
  have caller : Contains f k := by
    intro i r rd
    have read := frame.install prep done _ _ rd
    exact (same _ (.inr (Finmap.mem_of_lookup_eq_some rd))
      (Finmap.mem_of_lookup_eq_some read)).trans read
  obtain ⟨_,_,_,_,tracks,_⟩ := done.rows
  have new : Tracks plan.x (installed plan.jumps plan.jobs) k := by
    apply tracks.move
    intro d i m
    exact same _ (.inl (.inl ⟨d,m⟩)) (by by_contra n;exact tracks.away n d m)
  obtain ⟨core,rows',sp,data⟩ := tape.split box caller frame.safe new prep
  exact ⟨core,rows',_,sp,data⟩

def SiteProof (plan : Plan) (f : Heap) :=
  ∀ qs rs g, WithCuts plan qs rs g →
    ∃ l r, Segment.Ready l g ∧ Segment.Ready r (l.result 4 g) ∧
      siteArgs l r = siteArgs plan.west plan.east ∧
      ∀ i, Watch plan f i → l.Outside i ∧ r.Outside i

theorem SiteProof.replay (a : SiteProof plan f) (done : Joined plan qs rs k) :
    ∃ g, WithCuts plan qs rs g ∧ ∀ i, Watch plan f i → k.lookup i = g.lookup i := by
  obtain ⟨g,l,r,cut,lp,rp,eq,_,rfl⟩ := done.rows
  obtain ⟨l',r',lp',rp',eq',off⟩ := a _ _ _ cut
  obtain ⟨u,go,old,_⟩ := spliceSitesCoreRoutine_runs lp rp
  obtain ⟨v,run,new,_⟩ := spliceSitesCoreRoutine_runs lp' rp'
  rw [eq] at go
  rw [eq'] at run
  have same := old.symm.trans ((congrArg Store.heap (deterministic go run)).trans new)
  refine ⟨g,cut,?_⟩
  intro i m
  rw [same,siteHeap,(off _ m).2.keep,(off _ m).1.keep]

end DCH.Unified.Merger.PhysMergerFinal.Finish

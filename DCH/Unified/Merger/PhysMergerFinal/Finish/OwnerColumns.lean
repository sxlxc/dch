module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPorts
import Mathlib.Tactic

/-! A left fold of owner assignments realizes exactly the owner references of the concatenated lists, using final uniqueness. -/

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

open SpineFront ArchivePath TaggedLane Extract Crossing Sweep
open CutList hiding owners
namespace Indexing

variable {base old owned beforeHeap ext dst : Heap} {us : List Loc}
  {z : Loc} {lo hi : Loc} {rows : List (Bool × SiteData)} {ls rg : List ℕ}
  {mk : Anchors} {s₀ : SpineFront.Machine} {ws : Port → Word}


namespace OwnerPorts
variable {j : Fin 4} {o q : OwnerRec} {t : IncidentRec} {n : ℕ}

theorem project (j : Fin 4) (tags : DisjointCoreCreate.Relabel.Links) (o : OwnerRec) :
    vertex j (DisjointCoreCreate.Incident.owner tags o) =
      DisjointCoreCreate.Relabel.loc tags (vertex j o) := by fin_cases j <;> rfl

theorem observed (j : Fin 4) (os : List OwnerRec) (t : IncidentTable) (v : Loc) :
    (∃ o ∈ os, (t (vertex j o)).addr = (t v).addr ∧
      get j (os.foldl IncidentTable.assign t v) = some o.addr) ∨
    ((∀ o ∈ os, (t (vertex j o)).addr ≠ (t v).addr) ∧
      get j (os.foldl IncidentTable.assign t v) = get j (t v)) := by
  induction os generalizing t with
  | nil => simp
  | cons o os ih =>
    rw [List.foldl_cons]
    rcases ih (t.assign o) with ⟨p,mp,eq,loc⟩|⟨no,e⟩
    · exact .inl ⟨_,.tail _ mp,eq,loc⟩
    rw [assigned] at e
    split at e
    · next h => exact .inl ⟨_,List.mem_cons_self,h,e⟩
    next diff =>
      refine .inr ⟨?_,e⟩
      intro p m
      rcases List.mem_cons.mp m with rfl|m
      · exact diff
      exact no _ m

theorem assigned_slots (j : Fin 4) (os : List OwnerRec) (t : IncidentTable) (v : Loc)
    (prev : List OwnerRec)
    (old : ∀ n, get j (t v) = some n ↔ ∃ o ∈ prev, (vertex j o).addr = v.addr ∧ o.addr = n)
    (addr : ∀ o ∈ os, (t (vertex j o)).addr = (t v).addr ↔ (vertex j o).addr = v.addr)
    (uniq : ∀ o ∈ prev ++ os, ∀ p ∈ prev ++ os,
      (vertex j o).addr = (vertex j p).addr → o.addr = p.addr) (n : ℕ) :
    get j (os.foldl IncidentTable.assign t v) = some n ↔
      ∃ o ∈ prev ++ os, (vertex j o).addr = v.addr ∧ o.addr = n := by
  rcases observed j os t v with ⟨o,mo,e,now⟩|⟨no,now⟩
  · have same := (addr _ mo).mp e
    rw [now,Option.some.injEq]
    constructor
    · exact fun p => ⟨_,List.mem_append_right _ mo,same,p⟩
    rintro ⟨p,mp,a,rfl⟩
    exact uniq _ (List.mem_append_right _ mo) _ mp (same.trans a.symm)
  rw [now,old]
  constructor
  · rintro ⟨o,m,a,rfl⟩
    exact ⟨_,List.mem_append_left _ m,a,rfl⟩
  rintro ⟨o,m,a,rfl⟩
  exact ⟨_,(List.mem_append.mp m).resolve_right (fun m => no _ m ((addr _ m).mpr a)),a,rfl⟩

end OwnerPorts
end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish

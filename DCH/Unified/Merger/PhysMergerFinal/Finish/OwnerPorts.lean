module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OriginOld
import Mathlib.Tactic

/-! A uniform physical interface to the two owner contact columns and two source columns. -/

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

def vertex (j : Fin 4) (o : OwnerRec) := ![o.left,o.right,o.leftSrc,o.rightSrc] j
def get (j : Fin 4) (t : IncidentRec) :=
  ![t.contactLeft,t.contactRight,t.sourceLeft,t.sourceRight] j

theorem ptr (j : Fin 4) (n : ℕ) :
    incidentRow t (Fin.castAdd 6 j) = .ptr n ↔ get j t = some n := by
  rw [show incidentRow t (Fin.castAdd 6 j) = optPtr (get j t) by
    fin_cases j <;> simp +decide [get,incidentRow]]
  cases get j t <;> simp [optPtr]

theorem assigned (j : Fin 4) (tab : IncidentTable) (o : OwnerRec) (v : Loc) :
    get j (tab.assign o v) =
      if (tab (vertex j o)).addr = (tab v).addr then some o.addr else get j (tab v) := by
  fin_cases j <;> rfl

theorem mem (g : Graph x root base) (m : o ∈ owners x) (j : Fin 4) :
    vertex j o ∈ x.all := by
  obtain ⟨a,b,c,d⟩ := Placement.ownerEnds g o m
  fin_cases j
  · exact a
  · exact b
  · exact c
  exact d

theorem unique (g : Graph x root base) (logic : BareLogical x I K u)
    (m : o ∈ owners x) (mq : q ∈ owners x) (eq : vertex j o = vertex j q) : o = q := by
  fin_cases j
  · exact owner_unique_before (d:=false) logic m mq eq
  · exact owner_unique_before (d:=true) logic m mq eq
  · exact owner_source_unique_before (d:=false) g logic m mq eq
  exact owner_source_unique_before (d:=true) g logic m mq eq

theorem owner (slot : OwnerSlots x v t) (j : Fin 4) (n : ℕ) :
    get j t = some n ↔ ∃ o ∈ owners x, vertex j o = v ∧ o.addr = n := by
  have col : (get j t).toFinset =
      ((owners x).toFinset.filter (fun o => vertex j o = v)).image OwnerRec.addr := by
    fin_cases j
    · exact slot.left
    · exact slot.right
    · exact slot.before
    exact slot.after
  change n ∈ get j t ↔ _
  rw [←Option.mem_toFinset,col]
  simp [and_assoc]

theorem slots_of (ok : ∀ j n, get j t = some n ↔
    ∃ o ∈ owners x, vertex j o = v ∧ o.addr = n) : OwnerSlots x v t := by
  have col (j : Fin 4) : (get j t).toFinset =
      ((owners x).toFinset.filter (fun o => vertex j o = v)).image OwnerRec.addr := by
    ext n
    rw [Option.mem_toFinset]
    change get j t = some n ↔ _
    rw [ok]
    simp [and_assoc]
  exact ⟨col 0,col 1,col 2,col 3⟩

end OwnerPorts
end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish

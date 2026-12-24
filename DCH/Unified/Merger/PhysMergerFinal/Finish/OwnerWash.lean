module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPorts
import Mathlib.Tactic

/-! Only the owner records in the exterior archive still have contact and source references after washing. -/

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

private theorem marked (live : ViewGraph x root base old tab) (logic : Logical x I K u)
    (mp : mk.pivot ∈ x.all) (snap : Crossing.Snapshot x lo mk.pivot hi root ws)
    {s : SiteData} (m : s ∈ x.both) (own : s.owner = some o)
    (link : vertex j o = v) (alive : flip = true ∨ v ≠ mk.pivot) :
    damageMask x mk.pivot flip tab ws (tab v).addr (Fin.castAdd 6 j) ↔
      s.addr ∈ Crossing.selected x lo mk.pivot hi := by
  have nd := ArchivePath.unique live.graph
  rw [both_eq] at nd
  have mo : o ∈ owners x := List.mem_filterMap.mpr ⟨_,m,own⟩
  subst v
  have mv := mem live.graph mo j
  constructor
  · rintro ⟨a,ma,y,my,e,z,oz,_,row,field⟩
    have split_ : ∀ (i j : Fin 4) (jump : Bool),
        Fin.castAdd 6 j =
          (if jump then (if i = 2 then 5 else 6) else Fin.castAdd 6 i) →
        i = j ∧ jump = false := by decide
    obtain ⟨col,jump⟩ := split_ a.col j a.jump field
    have mz : z ∈ owners x := List.mem_filterMap.mpr ⟨_,my,oz⟩
    have dest : (tab (vertex j z)).addr = (tab (vertex j o)).addr := by
      simpa [Crossing.Job.dest,jump,Crossing.Job.vertex,col,vertex] using row
    have eq := live.placed.inj _ (List.mem_toFinset.mpr (mem live.graph mz j)) _
      (List.mem_toFinset.mpr mv) dest
    have match_ := unique live.graph logic.bare mz mo eq
    have same := (site_owner_apart live.graph my oz m own).2.mpr (congrArg OwnerRec.addr match_)
    rw [←same]
    apply (snap.image _).mp
    refine List.mem_map.mpr ⟨a.slot,?_,e⟩
    obtain ⟨p,mp,act⟩ := List.mem_flatMap.mp ma
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl|rfl|rfl|rfl|rfl <;> exact mp
  intro hit
  obtain ⟨y,my,z,oz,damaged,e⟩ := ownerSites_iff.mp hit
  obtain rfl := List.inj_on_of_nodup_map nd m my e
  obtain rfl := Option.some.inj (own.symm.trans oz)
  exact snap.slots_clear tab damaged j
    (alive.imp_right (fun h k => h ((nodeInj live.graph mv mp).mp k)))

private theorem missed (post : PostSlab root I J K G u b flip p xs h f (low s₀)
    owned beforeHeap x mk lo hi rows ls rg) (graph : Graph x root base)
    {s : SiteData} (m : s ∈ x.both) (own : s.owner = some o) :
    s.addr ∉ ids rows := by
  have nd := ArchivePath.unique graph
  rw [both_eq] at nd
  intro hit
  obtain ⟨y,my,e⟩ := List.mem_map.mp hit
  obtain ⟨at_,empty⟩ := post.plain y my
  obtain rfl := List.inj_on_of_nodup_map nd at_ m e
  rw [empty] at own
  contradiction

theorem owner_inherited
    (post : PostSlab root I J K G u b flip p xs h f (low s₀) owned beforeHeap x mk lo hi rows ls rg)
    (change : guardChange x mk lo hi flip xs beforeHeap ext root us)
    (live : ViewGraph x root base old tab) (ov : SpineOverlay x old h)
    (log : StageLog x root lo mk.pivot hi flip tab ws ext dst (ids rows))
    (edit : PerturbedEdit I K b p xs J G flip)
    (mp : mk.pivot ∈ x.all) (snap : Crossing.Snapshot x lo mk.pivot hi root ws)
    (mv : v ∈ x.all) (alive : flip = true ∨ v ≠ mk.pivot) (j : Fin 4) (n : ℕ) :
    DisjointCoreCreate.Incident.Read dst (tab v).addr (Fin.castAdd 6 j) (.ptr n) ↔
      ∃ s ∈ x.both, ¬Want x lo mk.pivot hi (ids rows) s.addr ∧
        ∃ o ∈ s.owner, vertex j o = v ∧ o.addr = n := by
  have low : (Fin.castAdd 6 j).val < 4 := j.isLt
  rw [cleansed post change live ov log edit mv alive,ptr,owner (live.owners _ mv)]
  constructor
  · rintro ⟨⟨o,mo,eq,addr⟩,no,_⟩
    obtain ⟨s,m,e⟩ := List.mem_filterMap.mp mo
    exact ⟨_,m,not_or.mpr ⟨mt (marked live post.logical mp snap m e eq alive).mpr no,
      missed post live.graph m e⟩,_,e,eq,addr⟩
  rintro ⟨s,m,free,o,own,eq,addr⟩
  exact ⟨⟨_,List.mem_filterMap.mpr ⟨_,m,own⟩,eq,addr⟩,mt
    (marked live post.logical mp snap m own eq alive).mp (fun hit => free (.inl hit)),
      fun ge => False.elim (by omega)⟩

end OwnerPorts
end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish

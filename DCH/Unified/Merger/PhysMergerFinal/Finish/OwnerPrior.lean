module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerWash
import Mathlib.Tactic

/-! The four owner fields entering the bridge stage contain exactly the carried archive owners, including on a replacement packet. -/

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

theorem inherited (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (loc : Located job tab) (prev : ∀ v ∈ job.data.all, TaggedLane.ViewIndex job.ext v (tab v) (TaggedLane.MaskedAt job.x h v))
    (mv : v ∈ job.data.all) (j : Fin 4) (n : ℕ) :
    get j (tab v) = some n ↔
      ∃ o ∈ owners job.data, (vertex j o).addr = v.addr ∧ o.addr = n := by
  obtain ⟨_,_,edited,_⟩ := actual
  obtain ⟨_,prior,_,_,_,_,live,ov,guard,snap,log⟩ := edited.audit
  obtain ⟨_,_,post,change⟩ := guard.slab
  have pv := ptr_of_located loc mv
  have rd := (prev v mv).record
  have cell : get j (tab v) = some n ↔ DisjointCoreCreate.Incident.Read job.ext (tab v).addr
      (Fin.castAdd 6 j) (.ptr n) := by
    rw [←ptr]
    refine ⟨fun p => ⟨_,rd,p⟩,?_⟩
    rintro ⟨_,lk,k⟩
    cases Option.some.inj (lk.symm.trans rd)
    exact k
  have old {o : OwnerRec} (mo : o ∈ owners job.data) : vertex j o ∈ job.x.all := by
    obtain ⟨s,ms,m⟩ := List.mem_filterMap.mp mo
    exact mem live.graph (List.mem_filterMap.mpr ⟨_,((carry_sites job s).mp ms).1,m⟩) _
  rw [cell]
  rcases entry_source job live.graph change mv with ⟨w,mw,alive,eq⟩|⟨rev,m⟩
  · have addr := pv.eq (kept_ptr post change live ov log edit mw alive eq)
    obtain ⟨pre,tail,span,_⟩ := job.post.model.span
    have mp : job.a.pivot ∈ job.x.all := inAll (b:=b) (by simp [span])
    rw [addr,owner_inherited post change live ov log edit mp snap mw alive]
    constructor
    · rintro ⟨s,ms,no,o,own,e,rfl⟩
      exact ⟨_,List.mem_filterMap.mpr ⟨_,(carry_sites job _).mpr ⟨ms,no⟩,own⟩,
        (congrArg Loc.addr e).trans eq,rfl⟩
    rintro ⟨o,mo,e,rfl⟩
    have vo := old mo
    obtain ⟨s,ms,own⟩ := List.mem_filterMap.mp mo
    obtain ⟨m,no⟩ := (carry_sites job _).mp ms
    exact ⟨_,m,no,_,own,graph_inj live.graph vo mw (e.trans eq.symm),rfl⟩
  subst flip
  have new_ := fresh_chart post change live ov log edit (fun i a b =>
    guard.split.sep i a (Finmap.mem_union.mpr (.inl b)))
  constructor
  · rintro ⟨_,lk,e⟩
    rw [(new_.fresh v m _ pv).1,incident_blank] at lk
    cases lk
    cases e
  rintro ⟨o,mo,e,_⟩
  exact (packet_off post change live ov edit m (old mo) e.symm).elim

end OwnerPorts
end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish

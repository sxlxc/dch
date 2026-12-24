module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OriginWash
import Mathlib.Tactic

/-! Old origin slots survive precisely on the retained sites, including the case where the pivot is replaced in place. -/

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
namespace Indexing

variable {base old owned beforeHeap ext dst : Heap} {us : List Loc}
  {z : Loc} {lo hi : Loc} {rows : List (Bool × SiteData)} {ls rg : List ℕ}
  {mk : Anchors} {s₀ : SpineFront.Machine} {ws : Port → Word}


open DisjointCoreCreate.Incident (Read)

theorem vertex_in (graph : Graph x root base) {s : SiteData} (m : s ∈ x.both) (d : Bool) :
    (s.endAt d).vertex ∈ x.all := by
  obtain ⟨sd,ms⟩ : ∃ sd, s ∈ x.archive sd :=
    (List.mem_append.mp m).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ms
  obtain ⟨_,l,r,_⟩ := (graph.resident sd).rows i hi
  cases d
  · exact l.1
  exact r.1

theorem graph_inj (graph : Graph x root base) (mv : v ∈ x.all) (mz : z ∈ x.all)
    (eq : v.addr = z.addr) : v = z := by
  have nd := graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  exact List.inj_on_of_nodup_map nd.2.1.1.1.1 mv mz eq

theorem packet_off
    (post : PostSlab root I J K G u b false p xs h f (low s₀) owned beforeHeap x mk lo hi rows ls rg)
    (change : guardChange x mk lo hi false xs beforeHeap ext root us)
    (live : ViewGraph x root base old tab) (ov : SpineOverlay x old h)
    (edit : PerturbedEdit I K b p xs J G false) (mv : v ∈ us) (mz : z ∈ x.all) :
    v.addr ≠ z.addr := by
  rw [guardChange,ite_eq_right (by decide),(post.plan edit).side] at change
  obtain ⟨patch,g',idx,e,_,step,dis,cells,eq,oldOff,ready,ends⟩ := change
  obtain ⟨_,_,⟨⟨_,lk,_⟩,_⟩,_⟩ := ready.assets _ mv
  intro e
  exact dis _ (Finmap.mem_of_lookup_eq_some lk) (e.symm ▸
    post.lane_live live ov step (loc_key mz))

def WasAt (s : SiteData) (d : Bool) (v : Loc) :=
  (s.endAt d).kind = .established ∧ (s.endAt d).vertex.addr = v.addr

theorem carry_sites (job : Work root I J K G u b flip p xs h f src out) (s : SiteData) :
    s ∈ job.data.both ↔ s ∈ job.x.both ∧
      ¬ Want job.x job.lo job.a.pivot job.hi (ids job.rows) s.addr := by
  rw [Data.both,job.post.archive]
  simp only [outerSites,Data.both,List.mem_append,List.mem_filter,decide_eq_true_eq]
  tauto

theorem prior_at (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (loc : Located job tab) (mv : v ∈ job.data.all) (d : Bool) (n : ℕ) :
    Read job.ext (tab v).addr (oi d) (.ptr n) ↔
      ∃ s ∈ job.data.both, WasAt s d v ∧ n = s.addr := by
  obtain ⟨_,_,edited,_⟩ := actual
  obtain ⟨_,prev,_,_,_,_,live,ov,guard,_,log⟩ := edited.audit
  obtain ⟨_,_,post,change⟩ := guard.slab
  have pv := ptr_of_located loc mv
  have src := entry_source job live.graph change mv
  rcases src with ⟨w,mw,alive,eq⟩|⟨rev,m⟩
  · have addr := pv.eq (kept_ptr post change live ov log edit mw alive eq)
    have high : 4 ≤ (oi d).val := by cases d <;> decide
    rw [addr,cleansed post change live ov log edit mw alive]
    have slot : incidentRow (prev w) (oi d) = .ptr n ↔ Origins.get (prev w) d = some n := by
      rw [show incidentRow (prev w) (oi d) = optPtr (Origins.get (prev w) d) by cases d <;> rfl]
      cases Origins.get (prev w) d <;> simp [optPtr]
    rw [slot,live.origins w mw d n]
    constructor
    · rintro ⟨⟨s,ms,⟨kind,vert⟩,rfl⟩,_,no⟩
      exact ⟨s,(carry_sites job s).mpr ⟨ms,no high⟩,⟨kind,vert ▸ eq⟩,rfl⟩
    rintro ⟨s,ms,⟨kind,vert⟩,rfl⟩
    obtain ⟨old,miss⟩ := (carry_sites job s).mp ms
    exact ⟨⟨s,old,⟨kind,graph_inj live.graph (vertex_in live.graph old d) mw
      (vert.trans eq.symm)⟩,rfl⟩,high_clear live mw high,fun _ => miss⟩
  subst flip
  have new_ := fresh_chart post change live ov log edit (fun i a b =>
    guard.split.sep i a (Finmap.mem_union.mpr (.inl b)))
  constructor
  · rintro ⟨_,lk,e⟩
    rw [(new_.fresh v m _ pv).1,incident_blank] at lk
    cases lk
    cases e
  rintro ⟨s,ms,⟨_,eq⟩,_⟩
  have old := ((carry_sites job s).mp ms).1
  exact (packet_off post change live ov edit m (vertex_in live.graph old d) eq.symm).elim

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish

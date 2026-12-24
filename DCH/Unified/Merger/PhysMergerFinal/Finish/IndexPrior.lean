module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexScrub
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexRetained
import Mathlib.Tactic

/-! Reading the old lane counts after removal of all affected records. -/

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

theorem entry_lane (job : Work root I J K G u b flip p xs h f src out)
    (graph : Graph job.x root base)
    (change : guardChange job.x job.a job.lo job.hi flip xs beforeHeap ext root job.vs)
    (mv : v ∈ job.data.lane d) :
    (∃ w ∈ job.x.lane d, (flip = true ∨ w ≠ job.a.pivot) ∧ w.addr = v.addr) ∨
    flip = false ∧ v ∈ job.vs := by
  obtain ⟨pre,tail,span,now⟩ := job.post.model.span
  have mp : job.a.pivot ∈ job.x.lane b := by simp [span]
  by_cases e : d = b
  · subst d
    by_cases fresh : v ∈ job.vs
    · by_cases rev : flip = true
      · rw [guardChange,ite_eq_left rev] at change
        obtain ⟨_,_,_,_,_,eq,_⟩ := change
        rw [eq] at fresh
        obtain rfl := List.mem_singleton.mp fresh
        exact .inl ⟨_,mp,.inl rev,rfl⟩
      exact .inr ⟨by simpa using rev,fresh⟩
    have n : v ∈ (pre ++ [job.lo]) ++ job.hi :: tail := by
      simp [now] at mv; simp;tauto
    exact .inl ⟨v,by simp [span]; simp at n;tauto,
      .inr (mem_remaining.mp (outside_span graph span n)).2,rfl⟩
  have other : d = !b := by cases b <;> cases d <;> first | rfl | contradiction
  rw [other,job.post.model.other,←other] at mv
  refine .inl ⟨v,mv,.inr ?_,rfl⟩
  rintro rfl
  exact e ((lane_side graph mv).symm.trans (lane_side graph mp))

theorem fresh_off
    (post : PostSlab root I J K G u b false p xs h f (low s₀) owned beforeHeap x mk lo hi rows ls rg)
    (change : guardChange x mk lo hi false xs beforeHeap ext root us)
    (live : ViewGraph x root base old tab) (ov : SpineOverlay x old h)
    (edit : PerturbedEdit I K b p xs J G false) (sep : owned.Disjoint ext)
    (m : v ∈ us) (d : Bool) : ∀ t ∈ HitBalance.slots x d, address names t ≠ v.addr := by
  rw [guardChange,ite_eq_right (by decide),(post.plan edit).side] at change
  obtain ⟨patch,g',idx,e,_,step,dis,cells,eq,oldOff,ready,ends⟩ := change
  obtain ⟨_,lk,_⟩ := ready.pointers.rows _ m
  have mi := Finmap.mem_of_lookup_eq_some lk
  have fresh : v.addr ∈ ext := by
    rw [eq,←Finmap.mem_keys,Passage.complete_keys,spliced,linked_keys,Finmap.mem_keys]
    exact Finmap.mem_union.mpr (.inl mi)
  intro t mt eq
  have mem : address names t ∈ base := by
    rw [←Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    rcases t with u|c
    · have mv : u ∈ x.lane d := by simpa [HitBalance.slots] using mt
      exact List.mem_append_left _ (loc_key (inAll mv))
    have mc : c ∈ x.cuts d := by simpa [HitBalance.slots] using mt
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Cut.both mc,List.mem_cons_self⟩)
  rw [eq] at mem
  have all : v.addr ∈ owned ∪ beforeHeap := by
    rw [←Finmap.mem_keys,post.domain,ov.keys,Finmap.mem_keys]
    exact live.placed.old mem
  exact (Finmap.mem_union.mp all).elim (fun m => sep _ m fresh) (oldOff _ mi)

theorem old_targets (job : Work root I J K G u b flip p xs h f src out)
    (hits : Targets job.x d (job.x.archive (!d))) : Targets job.x d (job.data.archive (!d)) := by
  rw [job.post.archive]
  exact fun _ m => hits _ (List.mem_filter.mp m).1

theorem same_hits {r q : IncidentRec} (eq : incidentRow r = incidentRow q) :
    r.hitSites = q.hitSites := by
  have inj : Function.Injective optPtr := by
    rintro (_|i) (_|j) e <;> simp_all [optPtr]
  funext j
  apply inj
  have h := congrFun eq (edgeFields j)
  fin_cases j <;> exact h


theorem previous_incident (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (hits : Targets job.x d (job.x.archive (!d))) (mv : v ∈ job.data.lane d)
    (idx : IncidentRec) (lookup : TaggedLane.ViewIndex job.ext v idx (TaggedLane.MaskedAt job.x h v)) :
    (idx.hitSites.read.map Word.ptr).Perm
      (requests names (job.data.archive (!d)) v.addr) := by
  obtain ⟨_,_,edited,_⟩ := actual
  obtain ⟨_,prev,_,_,_,_,live,ov,guard,_,log⟩ := edited.audit
  obtain ⟨_,_,post,change⟩ := guard.slab
  obtain ⟨_,lk,ptr,_⟩ := lookup.loc
  have seen : Ptr job.ext v idx.addr := ⟨_,lk,ptr⟩
  have ok : job.x.bodyIds.Nodup := (List.nodup_cons.mp live.graph.unique).2
  have old := old_targets job hits
  rcases entry_lane job live.graph change mv with ⟨u,mu,alive,pu⟩|⟨rev,nv⟩
  · have hu := seen.eq (kept_ptr post change live ov log edit (inAll mu) alive pu)
    obtain ⟨q,key,read,count,_⟩ := washed_row post change live ov log edit mu alive
    rw [key.trans hu.symm] at read
    have same := same_hits (Option.some.inj (lookup.record.symm.trans read))
    have slot : Sum.inl u ∈ HitBalance.slots job.x d := by simpa [HitBalance.slots] using mu
    have eq := (old.direct (unique_names ok) slot).requests_eq
    change requests names (job.data.archive (!d)) u.addr =
      (hitList (job.data.archive (!d)) (job.x.segment d u)).map Word.ptr at eq
    rw [same,←pu,eq,job.post.archive]
    exact count.map _
  subst flip
  have sep : job.owned.Disjoint _ :=
    fun i a b => guard.split.sep i a (Finmap.mem_union.mpr (.inl b))
  have blank := ((fresh_chart post change live ov log edit sep).fresh _ nv _ seen).1
  have same := same_hits (Option.some.inj (lookup.record.symm.trans blank))
  have off := fresh_off post change live ov edit sep nv d
  rw [targets_empty ok old off,same]
  exact List.Perm.refl _

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish

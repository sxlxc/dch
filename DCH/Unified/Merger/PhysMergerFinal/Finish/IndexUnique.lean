module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexFresh
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutShield
import Mathlib.Tactic

/-! All survivor and packet incident slots on the two lanes have distinct addresses, separate also from every current shortcut. -/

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


theorem ptr_of_located (loc : Located job tab) (m : v ∈ job.data.all) :
    Ptr job.ext v (tab v).addr := by
  obtain ⟨_,⟨⟨_,lk,ptr,_⟩,_⟩,e⟩ := loc _ m
  exact ⟨_,lk,by rw [e,ptr]⟩

theorem address_inj (job : Work root I J K G u b flip p xs h f src out)
    (mv : v ∈ job.data.all) (mz : z ∈ job.data.all) (e : v.addr = z.addr) : v = z := by
  obtain ⟨d,md⟩ := side_of_all mv
  obtain ⟨c,mc⟩ := side_of_all mz
  obtain ⟨_,lk,_,side,_⟩ := job.post.nodes d _ md
  obtain ⟨_,rd,_,side',_⟩ := job.post.nodes c _ mc
  rw [e] at lk
  cases Option.some.inj (lk.symm.trans rd)
  have q := side.symm.trans side'
  have eq : d = c := by cases d <;> cases c <;> simp [TieBookWrapper.bit] at q ⊢
  subst c
  exact List.inj_on_of_nodup_map (job.post.lanes d).unique md mc e

theorem entry_source (job : Work root I J K G u b flip p xs h f src out)
    (graph : Graph job.x root base)
    (change : guardChange job.x job.a job.lo job.hi flip xs beforeHeap ext root job.vs)
    (mv : v ∈ job.data.all) :
    (∃ w ∈ job.x.all, (flip = true ∨ w ≠ job.a.pivot) ∧ w.addr = v.addr) ∨
    flip = false ∧ v ∈ job.vs := by
  obtain ⟨d,md⟩ := side_of_all mv
  obtain ⟨pre,tail,span,now⟩ := job.post.model.span
  have mp : job.a.pivot ∈ job.x.lane b := by simp [span]
  have old (m : v ∈ remaining job.x job.a.pivot) :
      ∃ w ∈ job.x.all, (flip = true ∨ w ≠ job.a.pivot) ∧ w.addr = v.addr :=
    ⟨_,(mem_remaining.mp m).1,.inr (mem_remaining.mp m).2,rfl⟩
  by_cases e : d = b
  · subst d
    by_cases fresh : v ∈ job.vs
    · by_cases rev : flip = true
      · rw [guardChange,ite_eq_left rev] at change
        obtain ⟨_,_,_,_,_,eq,_⟩ := change
        rw [eq] at fresh
        obtain rfl := List.mem_singleton.mp fresh
        exact .inl ⟨_,inAll mp,.inl rev,rfl⟩
      exact .inr ⟨by simpa using rev,fresh⟩
    apply Or.inl
    apply old
    apply outside_span graph span
    simp [now] at md; simp;tauto
  have other : d = !b := by cases b <;> cases d <;> first | rfl | contradiction
  rw [other,job.post.model.other,←other] at md
  apply Or.inl
  apply old
  refine mem_remaining.mpr ⟨inAll md,?_⟩
  rintro rfl
  exact e ((lane_side graph md).symm.trans (lane_side graph mp))

theorem kept_ptr
    (post : PostSlab root I J K G u b flip p xs h f (low s₀) owned beforeHeap x mk lo hi rows ls rg)
    (change : guardChange x mk lo hi flip xs beforeHeap ext root us)
    (live : ViewGraph x root base old tab) (ov : SpineOverlay x old h)
    (log : StageLog x root lo mk.pivot hi flip tab ws ext dst (ids rows))
    (edit : PerturbedEdit I K b p xs J G flip) (mv : v ∈ x.all)
    (alive : flip = true ∨ v ≠ mk.pivot) (eq : v.addr = z.addr) :
    Ptr dst z (tab v).addr := by
  obtain ⟨_,lk,ptr,_⟩ := (post.current_index change live ov edit mv alive).loc
  have key : (revised x mk lo hi v).addr = v.addr := by
    rw [revised];split
    · subst v;rfl
    rfl
  refine ⟨_,?_,ptr⟩
  rw [key] at lk
  rw [←eq,log.read live.graph (archiveOff.old live.graph (List.mem_append_left _ (loc_key mv)))
    (fun _ hit => (writes_off live hit).2.2.2 (List.mem_map_of_mem mv)),lk]

theorem layout_unique (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (loc : Located job tab) :
    (∀ v ∈ job.data.all, ∀ z ∈ job.data.all, (tab v).addr = (tab z).addr → v = z) ∧
    (∀ i ∈ job.data.all.map (fun v => (tab v).addr),
      i ∉ (job.data.cuts false ++ job.data.cuts true).map Cut.addr) := by
  constructor
  · intro v mv z mz e
    obtain ⟨_,_,edited,_⟩ := actual
    obtain ⟨_,prev,_,_,_,_,live,ov,guard,_,log⟩ := edited.audit
    obtain ⟨_,_,post,change⟩ := guard.slab
    have pv := ptr_of_located loc mv
    have pz := ptr_of_located loc mz
    rw [←e] at pz
    have new_ (rev : flip = false) : Chart job.x prev job.ext job.vs := by
      subst flip
      exact fresh_chart post change live ov log edit (fun i a b =>
        guard.split.sep i a (Finmap.mem_union.mpr (.inl b)))
    apply address_inj job mv mz
    rcases entry_source job live.graph change mv with ⟨u,mu,alive,pu⟩|⟨rev,nu⟩
    · have hu := pv.eq (kept_ptr post change live ov log edit mu alive pu)
      rcases entry_source job live.graph change mz with ⟨w,mw,alive',pw⟩|⟨rev,nw⟩
      · have hw := pz.eq (kept_ptr post change live ov log edit mw alive' pw)
        obtain rfl := live.placed.inj _ (List.mem_toFinset.mpr mu)
          _ (List.mem_toFinset.mpr mw) (hu.symm.trans hw)
        exact pu.symm.trans pw
      exact ((new_ rev).fresh _ nw _ pz).2 _ mu hu |>.elim
    rcases entry_source job live.graph change mz with ⟨w,mw,alive,pw⟩|⟨_,nw⟩
    · exact (((new_ rev).fresh _ nu _ pv).2 _ mw
        (pz.eq (kept_ptr post change live ov log edit mw alive pw))).elim
    exact (new_ rev).unique _ nu _ nw _ pv pz
  intro i mi mem
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mi
  obtain ⟨c,mc,eq⟩ := List.mem_map.mp mem
  obtain ⟨d,n⟩ : ∃ d, c ∈ job.data.cuts d :=
    (List.mem_append.mp mc).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨u,mu,key,_⟩ := job.post.model.cuts d c n
  exact table_away actual edit loc (limb_cut (job:=job) mu List.mem_cons_self)
    _ mv (eq.symm.trans key)

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
